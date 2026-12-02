#!/usr/bin/env python3
"""Audit all stored declarations in a freshly replayed 2-CNF proof lane."""
import argparse
from array import array
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from replay import FORMAL, LANES, at, dump, environment, load, origins, sha

KINDS = frozenset(("axiom", "definition", "theorem", "opaque", "quotient",
                   "inductive", "constructor", "recursor"))
TRUSTED = {"propext": "Init.Core", "Quot.sound": "Init.Core",
           "Classical.choice": "Init.Prelude"}


class Inputs(dict):
    """Exact owned object identities and locked external search roots."""
    def __init__(self, external, direct):
        super().__init__()
        self.external = tuple(Path(p).resolve() for p in external)
        self.direct = direct


def checked_sha(path):
    before = path.stat()
    digest = sha(path)
    after = path.stat()
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
        raise ValueError(f"file changed during hashing: {path.name}")
    return digest


def check_material(module, parts, specs):
    if len(parts) not in (1, 3):
        raise ValueError(f"{module}: incomplete object identity")
    parts = [p.resolve() for p in parts]
    if parts != [parts[0]] and parts[1:] != [parts[0].with_suffix(".olean.server"),
                                           parts[0].with_suffix(".olean.private")]:
        raise ValueError(f"{module}: inconsistent object part paths")
    digests = {p.name: checked_sha(p) for p in parts}
    src_digest = ""
    if module in specs:
        base, expected, src, src_digest, _ = specs[module]
        if parts[0] != base.resolve() or digests != expected or checked_sha(src) != src_digest:
            raise ValueError(f"{module}: source or rebuilt object identity changed")
    else:
        if not any(parts[0] == at(root, module, ".olean").resolve() for root in specs.external):
            raise ValueError(f"{module}: not an object from the locked external roots")
        if module in specs.direct and digests[parts[0].name] != specs.direct[module]["olean_sha256"]:
            raise ValueError(f"{module}: direct dependency changed since compile")
    return (src_digest, *digests.values(), *([""] * (3 - len(parts))))


def inputs(lean, lane, replay, packages, overlay, *, smoke_test=None):
    version, manifest, revs, _, obj_roots, _, std = origins(lean, packages, overlay)
    folder = FORMAL / lane
    lockfile = folder / "sources.lock.json"
    lock = load(lockfile)
    bdir = (replay / lane).resolve()
    sums, verified = bdir / "replay-summary.json", bdir / "inputs-verified.json"
    prep = load(verified)
    receipt = bdir / "modules.jsonl"
    if prep["lane"] != lane or prep["dependency_revisions"] != revs \
       or prep["lane_lock_sha256"] != sha(lockfile) or prep["lake_manifest_sha256"] != sha(manifest) \
       or prep["lean_version"] != version \
       or set(prep["direct_external_objects"]) != set(lock["external_direct_imports"]):
        raise ValueError("built input lock or toolchain changed since compilation")
    rows = [json.loads(line) for line in receipt.read_text("utf-8").splitlines()]
    names = set(r["module"] for r in rows)
    if len(rows) != len(names):
        raise ValueError("duplicate compile receipt")
    if smoke_test is None:
        total = load(sums)
        if not total["passed"] or total["module_receipt_sha256"] != sha(receipt) \
           or total["compiled_from_source"] != len(lock["modules"]) \
           or names != set(lock["modules"]):
            raise ValueError("not a complete successful cold source rebuild of the selected lane")
    else:
        names = {smoke_test}
        if names & set(lock["modules"][smoke_test]["imports"]) or any(
                d in lock["modules"] for d in lock["modules"][smoke_test]["imports"]):
            raise ValueError("smoke target must be a compile leaf")
    project_dir = bdir / "obj"
    specs = Inputs([*obj_roots.values(), *std.values()], prep["direct_external_objects"])
    for r in rows:
        m = r["module"]
        if m not in names:
            continue
        spec = lock["modules"][m]
        if not r["passed"] or r["returncode"] != 0 or r["source_sha256"] != spec["sha256"] \
           or r["source"] != spec["source"] or r["header_imports"] != spec["imports"]:
            raise ValueError(f"{m}: compile receipt mismatch")
        base = at(project_dir, m, ".olean")
        src = folder / spec["source"]
        if not base.is_file() or checked_sha(src) != spec["sha256"] \
           or checked_sha(base) != r["objects"][base.name]:
            raise ValueError(f"{m}: input artifact mismatch")
        specs[m] = (base, r["objects"], src, spec["sha256"], spec["imports"])
    if set(specs) != names:
        raise ValueError("missing completed compile receipt")
    env = environment()
    env["LEAN_PATH"] = os.pathsep.join([str(project_dir), *(str(p) for p in obj_roots.values())])
    pins = {"sources.lock.json": sha(lockfile), "lake-manifest.json": sha(manifest)}
    if smoke_test is None:
        pins.update({"inputs-verified.json": sha(verified), "modules.jsonl": sha(receipt),
                     "replay-summary.json": sha(sums)})
    return version, revs, specs, env, pins



class Graph:
    def __init__(self):
        self.modules = []
        self.modules_by_name = {}
        self.names = []
        self.name_ids = {}
        self.providers = defaultdict(list)
        self.nodes = []

    def intern(self, name):
        old = self.name_ids.get(name)
        if old is not None:
            return old
        k = len(self.names)
        self.names.append(name)
        self.name_ids[name] = k
        return k

    def parse(self, lines, specs, executor):
        module = None
        seen_done = False
        futures = []
        scanned = time.monotonic()
        for line in lines:
            rec = line.rstrip("\r\n").split("\t")
            k, *r = rec
            if seen_done:
                raise ValueError("unexpected post-END scanner output")
            if k == "M" and module is None and len(r) in (4, 6):
                mod, is_module, count, *files = r
                if mod in self.modules_by_name or is_module not in ("0", "1"):
                    raise ValueError(f"duplicate module or invalid data for {mod}")
                modid = len(self.modules)
                self.modules_by_name[mod] = modid
                module = {"name": mod, "owned": mod in specs, "imports": [],
                          "count": int(count), "rows": [], "is_module": is_module == "1"}
                self.modules.append(module)
                futures.append(executor.submit(check_material, mod, [Path(f) for f in files], specs))
                names_in_module = set()
            elif k == "I" and module is not None and len(r) == 4 and not module["rows"]:
                if any(f not in ("0", "1") for f in r[1:]):
                    raise ValueError(f"bad import flags: {r}")
                module["imports"].append(tuple(r))
            elif k == "C" and module is not None and len(r) >= 5:
                name, kind, nt, nv, na, *tail = r
                tid, vid, aid = map(int, (nt, nv, na))
                if kind not in KINDS or name in names_in_module or min(tid, vid, aid) < 0:
                    raise ValueError(f"invalid or duplicate stored row for {module['name']}: {r[:5]}")
                if len(tail) != tid+vid+aid:
                    raise ValueError(f"truncated expression-reference row: {module['name']}:{name}")
                names_in_module.add(name)
                name_id = self.intern(name)
                node = len(self.nodes)
                self.providers[name_id].append(node)
                module["rows"].append(node)
                self.nodes.append((modid, name_id, kind, tid, vid,
                                   array("I", (self.intern(n) for n in tail))))
            elif k == "E" and module is not None and not r:
                if len(module["rows"]) != module["count"]:
                    raise ValueError(f"{module['name']}: incomplete constant table")
                module = None
                if len(self.modules) % 2000 == 0:
                    print(f"read {len(self.modules):,} module objects, {len(self.nodes):,} rows "
                          f"({round(time.monotonic()-scanned)} s)", flush=True)
            elif k == "DONE" and module is None and len(r) == 1 and int(r[0]) == len(self.modules):
                seen_done = True
            else:
                raise ValueError("unexpected extractor output: " + line[:500])
        if not seen_done or set(specs) - self.modules_by_name.keys():
            raise ValueError("incomplete extractor output or missing owned module")
        for m, f in zip(self.modules, futures):
            m["digests"] = f.result()

    def compute_module_closures(self):
        """Every actual original import is inside this closure. Preserve but widen
        away import flags, never adding unrelated sibling projects."""
        outgoing = [[] for _ in self.modules]
        inbound = [0 for _ in self.modules]
        self.scope = [1 << m for m, _ in enumerate(self.modules)]
        for i, m in enumerate(self.modules):
            for dep_name in sorted({x[0] for x in m["imports"]}):
                if dep_name not in self.modules_by_name:
                    raise ValueError(f"{m['name']}: missing import {dep_name}")
                dep = self.modules_by_name[dep_name]
                outgoing[dep].append(i)
                inbound[i] += 1
        ready = deque(i for i, count in enumerate(inbound) if not count)
        done = 0
        while ready:
            dep = ready.popleft()
            done += 1
            for i in outgoing[dep]:
                self.scope[i] |= self.scope[dep]
                inbound[i] -= 1
                if not inbound[i]:
                    ready.append(i)
        if done != len(self.modules):
            raise ValueError("cycle in the module import graph")

    def roots(self):
        return [n for m in self.modules if m["owned"] for n in m["rows"]]

    def compute_axioms(self):
        """Work list of monotone union on ALL reachable resolved edges.
        It reaches the least fixed point even at inductive/reduction cycles.
        An unknown declaration or graph scope is never silently skipped."""
        self.compute_module_closures()
        roots = self.roots()
        if not roots:
            raise ValueError("no stored declaration roots found")
        self.chosen = [None] * len(self.nodes)
        reachable = bytearray(len(self.nodes))
        todo = deque(roots)
        for u in roots:
            reachable[u] = 1
        reverse = [None] * len(self.nodes)
        module_mask = [1 << j for j in range(len(self.modules))]
        self.axiom_nodes = []
        self.all_axiom_masks = [0] * len(self.nodes)
        self.widened = 0
        reached = 0
        edge_count = 0
        while todo:
            node = todo.popleft()
            mod, name, kind, _tyn, _vn, refs = self.nodes[node]
            scope = self.scope[mod]
            reached += 1
            if kind == "axiom":
                self.all_axiom_masks[node] = 1 << len(self.axiom_nodes)
                self.axiom_nodes.append(node)
            chosen = []
            all_selected = set()
            for ref in refs:
                options = tuple(j for j in self.providers[ref] if scope & module_mask[self.nodes[j][0]])
                if not options:
                    raise ValueError(f"unresolved {self.modules[mod]['name']}:{self.names[name]} -> {self.names[ref]}")
                if len(options) > 1:
                    self.widened += 1
                chosen.append(options)
                all_selected.update(options)
            if self.modules[mod]["owned"]:
                self.chosen[node] = chosen
            for dep in all_selected:
                if reverse[dep] is None:
                    reverse[dep] = array("I")
                reverse[dep].append(node)
                edge_count += 1
                if not reachable[dep]:
                    reachable[dep] = 1
                    todo.append(dep)
        print(f"resolved {reached:,} reachable stored bodies, {edge_count:,} dependency edges; "
              f"{self.widened:,} multiply-resolved references", flush=True)
        changing = deque(self.axiom_nodes)
        masks = self.all_axiom_masks
        while changing:
            n = changing.popleft()
            for parent in (reverse[n] or ()):
                new = masks[parent] | masks[n]
                if new != masks[parent]:
                    masks[parent] = new
                    changing.append(parent)
        return roots, reached, edge_count

    def mask_names(self, mask):
        names = []
        while mask:
            bit = mask & -mask
            index = bit.bit_length() - 1
            node = self.axiom_nodes[index]
            mid, nameid = self.nodes[node][:2]
            names.append((self.modules[mid]["name"], self.names[nameid]))
            mask ^= bit
        return sorted(names)

    def names_text(self, mask):
        return ";".join(f"{m}:{n}" for m, n in self.mask_names(mask))

    def write_artifact_receipts(self, out):
        def put(file, columns, rows):
            with (out / file).open("w", encoding="utf-8", newline="") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(columns)
                writer.writerows(rows)
        indices = sorted(range(len(self.modules)), key=lambda j:self.modules[j]["name"])
        put("object-identities.tsv",
            ["module", "owned", "module_style", "source_sha256", "olean_sha256",
             "server_sha256", "private_olean_sha256"],
            ((m["name"], int(m["owned"]), int(m["is_module"]), *m["digests"])
             for j in indices for m in [self.modules[j]]))
        put("imports.tsv", ["module", "ordinal", "import", "is_exported", "import_all", "is_meta"],
            ((self.modules[j]["name"], i, *imp) for j in indices
             for i, imp in enumerate(self.modules[j]["imports"])))
        put("modules.tsv", ["module", "stored_declarations", "stored_theorem_declarations"],
            ((m["name"], m["count"], sum(self.nodes[n][2] == "theorem" for n in m["rows"]))
             for j in indices for m in [self.modules[j]] if m["owned"]))
        def cases():
            for j in indices:
                m = self.modules[j]
                if not m["owned"]:
                    continue
                nodes = sorted(enumerate(m["rows"]), key=lambda p:self.names[self.nodes[p[1]][1]])
                for i, n in nodes:
                    modid, nameid, kind, nt, nv, refs = self.nodes[n]
                    if modid != j:
                        raise ValueError("misplaced stored row")
                    groups = [0,0,0]
                    for offset, selected in enumerate(self.chosen[n]):
                        group = 0 if offset < nt else 1 if offset < nt+nv else 2
                        for dep in selected:
                            groups[group] |= self.all_axiom_masks[dep]
                    complete = groups[0] | groups[1] | groups[2]
                    if kind != "axiom" and complete != self.all_axiom_masks[n]:
                        raise ValueError("fixed point disagrees with row detail")
                    yield (m["name"], self.names[nameid], i, kind, nt, nv, len(refs)-nt-nv,
                           *(self.names_text(mask) for mask in groups),
                           self.names_text(self.all_axiom_masks[n]))
        put("declarations.tsv",
            ["module", "declaration", "olean_ordinal_zero_based", "kind", "type_references",
             "body_references", "metadata_references", "type_axiom_upper_bound",
             "body_axiom_upper_bound", "metadata_axiom_upper_bound", "axiom_upper_bound"],
            cases())


def audit(lean, lane, replay, out, packages, overlay=None, *, smoke_test=None):
    started = time.monotonic()
    version, revs, specs, env, pins = inputs(lean, lane, replay, packages, overlay,
                                            smoke_test=smoke_test)
    out.mkdir(parents=True, exist_ok=False)
    fin = out / "root-modules.txt"
    fin.write_text("\n".join(sorted(specs)) + "\n", encoding="utf-8", newline="\n")
    lsrc = Path(__file__).with_name("StoredAudit.lean").resolve()
    print(f"{lane}: scanning all declarations in {len(specs)} rebuilt modules", flush=True)
    graph = Graph()
    with (out / "extractor-stderr.log").open("wb") as stderr:
        with subprocess.Popen([str(lean), "-j1", "-s", "65536", "-DwarningAsError=true",
                               "--run", str(lsrc), str(fin)],
                              stdout=subprocess.PIPE, text=True, encoding="utf-8", stderr=stderr,
                              env=env, cwd=out,
                              creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0) as sp, \
             ThreadPoolExecutor(max_workers=3) as executor:
            try:
                graph.parse(sp.stdout, specs, executor)
                if sp.wait() != 0:
                    raise ValueError("Lean extractor failed")
            except BaseException:
                if sp.poll() is None:
                    sp.kill()
                raise
    for m in graph.modules:
        n = m["name"]
        if n in specs and [r[0] for r in m["imports"]] != specs[n][4]:
            raise ValueError(f"{n}: stored import header disagrees with the source lock")
    roots, reachable, edges = graph.compute_axioms()
    graph.write_artifact_receipts(out)
    union = 0
    for n in roots:
        union |= graph.all_axiom_masks[n]
    count_kinds = Counter(graph.nodes[n][2] for n in roots)
    union_names = graph.mask_names(union)
    untrusted = [(m, n) for m, n in union_names
                 if TRUSTED.get(n) != m or graph.modules[graph.modules_by_name[m]]["owned"]]
    passed = not untrusted and not count_kinds["axiom"]
    result = {
        "passed": passed,
        "scope": f"{lane}: " + ("full lane" if smoke_test is None else "diagnostic smoke only"),
        "toolchain": version,
        "dependency_revisions": revs,
        "input_replay_pins": pins,
        "method": "Stored type, value, opaque proof, recursor reductions and constructor metadata; "
                  "conservative union of same-named payloads in original import closures and a "
                  "least fixed point of recursively reachable axiom references.",
        "project_modules": len(specs),
        "project_objects_recompiled": len(specs),
        "declarations": len(roots),
        "theorem_declarations": count_kinds["theorem"],
        "direct_project_axioms": count_kinds["axiom"],
        "declaration_kinds": dict(count_kinds),
        "object_modules_with_dependencies": len(graph.modules),
        "reachable_declaration_occurrences": reachable,
        "resolved_dependency_edges": edges,
        "references_with_multiple_possible_payloads": graph.widened,
        "axiom_upper_bound_module_and_name": union_names,
        "untrusted_axioms": untrusted,
        "unresolved_references": 0,
        "seconds": round(time.monotonic() - started, 3),
        "auditor_sha256": {p.name: sha(p) for p in
                           (lsrc, Path(__file__).resolve(), FORMAL / "scripts" / "replay.py")},
        "report_sha256": {name: sha(out / name) for name in
                          ("declarations.tsv", "imports.tsv", "modules.tsv", "object-identities.tsv",
                           "root-modules.txt")},
    }
    dump(out / "receipt.json", result)
    print(f"{'PASS' if passed else 'FAIL'} {lane}: {len(roots)} declarations "
          f"({count_kinds['theorem']} theorem declarations); unexpected axiom occurrences {len(untrusted)}",
          flush=True)
    return 0 if passed else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lane", required=True, choices=LANES)
    ap.add_argument("--replay", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path, help="new audit output directory")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--packages", type=Path, default=FORMAL / ".lake" / "packages")
    ap.add_argument("--mathlib-objects", type=Path)
    args = ap.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        ap.error("could not find Lean")
    return audit(Path(lean).resolve(), args.lane, args.replay.resolve(), args.out.resolve(),
                 args.packages.resolve(),
                 args.mathlib_objects.resolve() if args.mathlib_objects else None)


if __name__ == "__main__":
    raise SystemExit(main())
