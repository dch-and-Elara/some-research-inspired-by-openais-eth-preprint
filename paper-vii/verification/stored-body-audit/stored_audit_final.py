#!/usr/bin/env python3
"""Audit raw Lean 4.24 stored bodies (not merged name/owner lookups)."""
import argparse
from array import array
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

KINDS = frozenset(("axiom", "definition", "theorem", "opaque", "quotient",
                   "inductive", "constructor", "recursor"))
TRUSTED = {"propext": "Init.Core", "Quot.sound": "Init.Core",
           "Classical.choice": "Init.Prelude"}


def sha256(path):
    before = path.stat()
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    after = path.stat()
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
        raise ValueError(f"artifact changed while hashing: {path}")
    return digest


def read_json(path):
    return json.loads(path.read_bytes())


def checked_pin(pins, found, expected, location):
    if found != expected:
        raise ValueError(f"digest mismatch for {location}: {found} != {expected}")
    pins[location] = found


def load_profile(args):
    pins = {}
    if args.profile == "paper7":
        comp = args.repo / "paper-vii/verification/windows/compile"
        local = args.replay / "manifest.json"
        public = comp / "manifest.json"
        checked_pin(pins, sha256(local), sha256(public), "compile/manifest.json")
        manifest = read_json(public)
        rows = [json.loads(r) for r in (comp / "compile.jsonl").read_text("utf-8").splitlines()]
        if not all(r["ok"] and r["status"] == 0 for r in rows):
            raise ValueError("paper7 public compile receipt includes failure")
        pins["compile/compile.jsonl"] = sha256(comp / "compile.jsonl")
        found = dict((r["module"], r["source_sha256"]) for r in rows)
        if found != manifest["sources"] or len(rows) != len(found):
            raise ValueError("paper7 source mismatch or duplicate compile receipt")
        specs = {}
        for r in rows:
            m = r["module"]
            mp = Path(*m.split("."))
            formal = args.repo / "paper-vii/formal"
            candidates = [formal / mp.with_suffix(".lean"), formal / "Legacy" / mp.with_suffix(".lean")]
            choices = [p for p in candidates if p.is_file()]
            if len(choices) != 1:
                raise ValueError(f"missing or ambiguous public source path for {m}: {choices}")
            src = choices[0]
            specs[m] = (args.replay / "obj" / mp.with_suffix(".olean"),
                        r["sha256"], src, r["source_sha256"])
        return specs, manifest["dependency_paths"], manifest["lean_sha256"], pins

    pub = args.repo / "checked-retained-execution"
    oldfiles = pub / "verification/formal-replay.json"
    sources = pub / "formal/manifest.json"
    rec = read_json(oldfiles)["variants"][args.profile]
    pin_sources = read_json(sources)["variants"][args.profile]["sources"]
    pins["verification/formal-replay.json"] = sha256(oldfiles)
    pins["formal/manifest.json"] = sha256(sources)
    for file, field in (
        ("plan.json", "original_plan_sha256"),
        ("environment.json", "original_environment_sha256"),
        ("summary.json", "original_summary_sha256"),
        ("verified-parent-modules.json", "original_verified_parent_manifest_sha256"),
    ):
        checked_pin(pins, sha256(args.replay / file), rec[field], file)
    env = read_json(args.replay / "environment.json")
    roots = env["lean_path"].split(os.pathsep)
    if Path(roots[0]).resolve() != (args.replay / "olean").resolve():
        raise ValueError("project import directory disagrees with pinned environment")
    ps = read_json(args.replay / "plan.json")["sources"]
    parent = read_json(args.replay / "verified-parent-modules.json")
    summary = read_json(args.replay / "summary.json")
    expected_leaves = set(ps) - set(parent)
    if not summary["passed"] or set(rec["recompiled_in_final_pass"]) != expected_leaves:
        raise ValueError("paper6 final replay root mismatch")
    if set(ps) != set(pin_sources) or not set(parent) <= set(ps):
        raise ValueError("paper6 source inventory mismatch")
    for m in sorted(expected_leaves):
        f = args.replay / "logs" / (m + ".json")
        row = read_json(f)
        if not row["passed"] or row["returncode"] != 0 or row["unexpected_axioms"]:
            raise ValueError(f"paper6 bad replay leaf: {m}")
        pins[f"logs/{m}.json"] = sha256(f)
        parent[m] = row
    specs = {}
    for m, r in parent.items():
        pin = pin_sources[m]["sha256"]
        if ps[m]["sha256"] != pin or r["source_sha256"] != pin:
            raise ValueError(f"paper6 source hash disagrees: {m}")
        src = pub / "formal/sources" / pin_sources[m]["layer"] / (m + ".lean")
        specs[m] = (args.replay / "olean" / (m + ".olean"), r["object_sha256"], src, pin)
    return specs, roots[1:], env["lean_sha256"], pins


def check_material(module, parts, specs):
    if module in specs:
        base, expected, src, src_expected = specs[module]
        if parts[0].resolve() != base.resolve():
            raise ValueError(f"unexpected file selected for {module}: {parts[0]}")
        if src is not None:
            actual_src = sha256(src)
            if actual_src != src_expected:
                raise ValueError(f"source hash disagrees for {module}: {actual_src}")
    else:
        expected = src_expected = None
    digests = [sha256(p) for p in parts]
    if expected and digests[0] != expected:
        raise ValueError(f"object hash disagrees for {module}: {digests[0]} != {expected}")
    return (src_expected or "", *digests, *([""] * (3-len(digests))))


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
                if module["is_module"] and module["owned"]:
                    # Historical pins supplied by these profiles attest only to the one legacy
                    # .olean file. Do not silently audit unpinned project private parts.
                    raise ValueError(f"{mod}: project private parts have no old pin")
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


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("profile", choices=["paper7", "main", "binary", "fixture"])
    ap.add_argument("--repo", type=Path)
    ap.add_argument("--replay", required=True, type=Path)
    ap.add_argument("--lean", required=True, type=Path)
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--fixtures", nargs="+")
    args = ap.parse_args()
    started = time.monotonic()
    lean = args.lean.resolve()
    git_revision = None
    if args.profile == "fixture":
        if not args.fixtures or len(args.fixtures) != len(set(args.fixtures)):
            raise ValueError("missing or duplicate fixture modules")
        specs = {}
        deps, lean_sha, pins = [], None, {}
        project_dir = args.replay.resolve()
        for n in args.fixtures:
            p = project_dir / Path(*n.split(".")).with_suffix(".olean")
            specs[n] = (p, sha256(p), None, None)
    else:
        if args.repo is None:
            raise ValueError("missing public source checkout")
        git_revision = subprocess.check_output(["git",f"--git-dir={args.repo / '.git'}","rev-parse","HEAD"],
                                               text=True).strip()
        specs, deps, lean_sha, pins = load_profile(args)
        project_dir = (args.replay / ("obj" if args.profile == "paper7" else "olean")).resolve()
    lean_digest = sha256(lean)
    if lean_sha is not None and lean_digest != lean_sha:
        raise ValueError("Lean executable differs from replay pin")
    lean_version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.24.0," not in lean_version or "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" not in lean_version:
        raise ValueError("this extractor is for the pinned Lean 4.24.0 release")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    fin = out / "root-modules.txt"
    fin.write_text("\n".join(sorted(specs)) + "\n", encoding="utf-8", newline="\n")
    lsrc = Path(__file__).with_name("StoredAudit.lean").resolve()
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env["LEAN_PATH"] = os.pathsep.join([str(project_dir)] + deps)
    print(f"{args.profile}: auditing {len(specs):,} project modules using {lean_version}", flush=True)
    graph = Graph()
    with (out / "extractor-stderr.log").open("wb") as stderr:
        with subprocess.Popen([str(lean), "-j", "1", "-s", "65536", "-DwarningAsError=true",
                               "--run", str(lsrc), str(fin)],
                              stdout=subprocess.PIPE, text=True, encoding="utf-8", stderr=stderr,
                              env=env, cwd=out) as sp, ThreadPoolExecutor(max_workers=4) as executor:
            try:
                graph.parse(sp.stdout, specs, executor)
                if sp.wait() != 0:
                    raise ValueError("Lean extractor failed")
            except BaseException:
                sp.kill()
                raise
    roots, reachable, edges = graph.compute_axioms()
    graph.write_artifact_receipts(out)
    union = 0
    for n in roots:
        union |= graph.all_axiom_masks[n]
    count_kinds = Counter(graph.nodes[n][2] for n in roots)
    union_names = graph.mask_names(union)
    untrusted = [(m,n) for m,n in union_names
                 if TRUSTED.get(n) != m or graph.modules[graph.modules_by_name[m]]["owned"]]
    passed = not untrusted and not count_kinds["axiom"]
    result = {
        "passed": passed, "scope": args.profile, "revision": git_revision,
        "toolchain": lean_version, "toolchain_executable_sha256": lean_digest,
        "input_replay_pins": pins,
        "method": "raw type, value, opaque proof, recursor reduction and constructor metadata, "
                  "conservative per-original-import-closure union of same-named stored payloads; "
                  "least fixed point on all reachable references",
        "project_modules": len(specs), "declarations": len(roots),
        "theorem_declarations": count_kinds["theorem"], "direct_project_axioms": count_kinds["axiom"],
        "declaration_kinds": dict(count_kinds), "object_modules_with_dependencies": len(graph.modules),
        "reachable_declaration_occurrences": reachable, "resolved_dependency_edges": edges,
        "references_with_multiple_possible_payloads": graph.widened,
        "axiom_upper_bound_module_and_name": union_names, "untrusted_axioms": untrusted,
        "unresolved_references": 0, "project_objects_recompiled": 0,
        "seconds": round(time.monotonic()-started,3),
        "auditor_sha256": {p.name:sha256(p) for p in (lsrc, Path(__file__).resolve())},
        "report_sha256": {p.name:sha256(p) for p in sorted(out.iterdir()) if p.is_file()},
    }
    (out / "receipt.json").write_text(json.dumps(result, ensure_ascii=False, indent=2,
                                                sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, sort_keys=True, ensure_ascii=True), flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())

