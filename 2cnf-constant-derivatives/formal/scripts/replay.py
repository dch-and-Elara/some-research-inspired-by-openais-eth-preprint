#!/usr/bin/env python3
"""Rebuild the closed proof inputs from source, one isolated object path per lane."""
import argparse
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import file_digest
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

FORMAL = Path(__file__).resolve().parent.parent
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MATHLIB_COMMIT = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LANES = ("hard", "readtwo")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def sha(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def dump(path, doc):
    path.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8", newline="\n")


def at(root, mod, extension):
    if not MODULE.fullmatch(mod):
        raise ValueError(f"invalid module name: {mod}")
    return root.joinpath(*mod.split(".")).with_suffix(extension)


def environment():
    e = dict(os.environ)
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        e.pop(k, None)
    e["GIT_OPTIONAL_LOCKS"] = "0"
    return e


def proc(args, *, env=None, cwd=FORMAL):
    return subprocess.run([str(a) for a in args], env=env, cwd=cwd,
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace",
                          creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0)


def get(args, *, env=None, cwd=FORMAL):
    r = proc(args, env=env, cwd=cwd)
    if r.returncode:
        raise ValueError(f"{Path(args[0]).name} returned {r.returncode}:\n{r.stdout}{r.stderr}")
    return r.stdout.strip()


def one_path(name, matches):
    matches = set(p.resolve() for p in matches if p.is_file())
    if len(matches) != 1:
        raise ValueError(f"missing or ambiguous dependency {name}: {len(matches)} matches")
    return matches.pop()


def origins(lean, package_root, mathlib_objects=None):
    env = environment()
    version = get([lean, "--version"], env=env)
    if "version 4.24.0," not in version or LEAN_COMMIT not in version:
        raise ValueError(f"expected pinned Lean 4.24.0, got {version}")
    lib = Path(get([lean, "--print-libdir"], env=env)).resolve()
    lean_src = Path(get([lean, "--print-prefix"], env=env)).resolve() / "src" / "lean"

    manifest_file = FORMAL / "lake-manifest.json"
    manifest = load(manifest_file)
    packages = manifest["packages"]
    package_pins = {p["name"]: p["rev"] for p in packages}
    if package_pins.get("mathlib") != MATHLIB_COMMIT:
        raise ValueError("Mathlib manifest has the wrong revision")
    src_paths, obj_paths = {}, {}
    for p in packages:
        name, pin = p["name"], p["rev"]
        if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name) or p["type"] != "git":
            raise ValueError(f"bad dependency manifest row: {name}")
        folder = (package_root / name).resolve()
        gitdir = folder / ".git"
        args = ["git", f"--git-dir={gitdir}"] if gitdir.is_dir() else ["git", "-C", folder]
        actual = get([*args, "rev-parse", "HEAD"], env=env)
        if actual != pin:
            raise ValueError(f"{name} expected Git revision {pin}; got {actual}")
        src_paths[name] = folder
        obj_paths[name] = folder / ".lake" / "build" / "lib" / "lean"
    if mathlib_objects is not None:
        # Lean 4.24 chooses the first root with the entire namespace, not
        # the first directory holding the requested individual module.
        if set(x.name for x in mathlib_objects.iterdir()) != {"Mathlib"}:
            raise ValueError("offline Mathlib root must contain only the Mathlib namespace")
        obj_paths["mathlib"] = mathlib_objects.resolve()
    standard = {"LeanRelease": lib}
    standard_src = {"LeanRelease": lean_src, "LeanReleaseLake": lean_src / "lake"}
    return version, manifest_file, package_pins, src_paths, obj_paths, standard_src, standard


def allocate_lane(lane, out, src_paths, obj_paths, standard_src, standard, check_cache):
    folder = FORMAL / lane
    data = load(folder / "sources.lock.json")
    roots = data["roots"]
    modules = data["modules"]
    if data["lane"] != lane or len(roots) == 0 or len(set(roots)) != len(roots):
        raise ValueError(f"invalid lane lock: {lane}")
    src = (folder / "src").resolve()
    obj = (out / lane / "obj").resolve()
    log = (out / lane / "logs").resolve()
    obj.mkdir(parents=True)
    log.mkdir()
    sources = {m: at(src, m, ".lean") for m in modules}
    objects = {m: at(obj, m, ".olean") for m in modules}
    if set(p.resolve() for p in src.rglob("*.lean")) != set(sources.values()):
        raise ValueError(f"missing or surplus source file in {lane}")
    if len({str(p).casefold() for p in sources.values()}) != len(sources):
        raise ValueError(f"case-colliding module paths in {lane}")
    vendor = data["external_direct_imports"]
    externals = set(d for spec in modules.values() for d in spec["imports"] if d not in modules)
    if set(vendor) != externals:
        raise ValueError(f"incorrect external dependency inventory in {lane}")
    inspected_external = {}
    for dep, old in vendor.items():
        sources[dep] = one_path(dep, [at(q, dep, ".lean") for q in [*src_paths.values(), *standard_src.values()]])
        objects[dep] = one_path(dep, [at(q, dep, ".olean") for q in [*obj_paths.values(), *standard.values()]])
        digest = sha(objects[dep])
        if check_cache and old["original_olean_sha256"] != digest:
            raise ValueError(f"{lane}: historical dependency object mismatch: {dep}")
        inspected_external[dep] = {"olean_sha256": digest,
                                   "matches_historical_olean": old["original_olean_sha256"] == digest}
    for m, spec in modules.items():
        f = sources[m]
        if not f.is_file() or sha(f) != spec["sha256"]:
            raise ValueError(f"{lane}: missing or hash-mismatched source: {m}")
        loc = spec["source"]
        if f.relative_to(folder).as_posix() != loc:
            raise ValueError(f"{lane}: noncanonical source path for {m}")
        if any(at(q, m, ".olean").exists() for q in [*obj_paths.values(), *standard.values()]):
            raise ValueError(f"{lane}: external package shadows local module {m}")

    edges, reverse, pending = {}, defaultdict(list), {}
    for m, spec in modules.items():
        edges[m] = set(d for d in spec["imports"] if d in modules)
        if len(set(spec["imports"])) != len(spec["imports"]):
            raise ValueError(f"{lane}:{m}: repeated import in lock")
        pending[m] = len(edges[m])
        for d in edges[m]:
            reverse[d].append(m)
    seen, levels, queue = set(), {}, [(m, 0, False) for m in roots]
    while queue:
        m, k, returning = queue.pop()
        if returning:
            seen.add(m)
            continue
        if levels.get(m, -1) >= k:
            continue
        if k >= len(modules):
            raise ValueError(f"{lane}: cycle in locked import DAG")
        levels[m] = k
        queue.extend((d, k+1, False) for d in edges[m])
        seen.add(m)
    if seen != set(modules):
        raise ValueError(f"missing root coverage or unneeded modules in {lane}")
    env = environment()
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in [obj, *obj_paths.values()])
    env["LEAN_SRC_PATH"] = os.pathsep.join(str(x) for x in [src, *src_paths.values()])
    return {"lane": lane, "dir": out / lane, "src": src, "obj": obj, "log": log,
            "data": data, "modules": modules, "sources": sources, "objects": objects,
            "external": inspected_external, "reverse": reverse, "pending": pending,
            "levels": levels, "env": env}


def check_paths(r, expected, label, module):
    if r.returncode != 0:
        raise ValueError(f"{module}: {label} returned {r.returncode}")
    actual = [Path(l).resolve() for l in r.stdout.splitlines() if l]
    if actual != expected:
        names = [p.name for p in actual]
        raise ValueError(f"{module}: {label} differs from lock (selected basenames: {names})")


def compile_module(lean, lane, mod):
    started = time.monotonic()
    src, obj = lane["sources"][mod], lane["objects"][mod]
    deps = lane["modules"][mod]["imports"]
    env = lane["env"]
    r = {"module": mod, "source": lane["modules"][mod]["source"],
         "source_sha256": lane["modules"][mod]["sha256"],
         "header_imports": deps}
    log = at(lane["log"], mod, ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w", encoding="utf-8", newline="\n") as f:
        def run(args):
            h = proc([lean, *args], env=env, cwd=lane["dir"])
            f.write(h.stdout)
            f.write(h.stderr)
            return h

        try:
            if sha(src) != r["source_sha256"]:
                raise ValueError("source changed before compilation")
            h = run(["--src-deps", src])
            check_paths(h, [lane["sources"][d] for d in deps], "source header", mod)
            h = run(["--deps", src])
            check_paths(h, [lane["objects"][d] for d in deps], "object resolution", mod)
            h = run(["-j1", "-s", "65536", "-DwarningAsError=true",
                     f"--root={lane['src']}", "-o", obj, src])
            r["returncode"] = h.returncode
            if h.returncode != 0 or not obj.is_file():
                raise ValueError("Lean compilation failed; see per-module log")
            if re.search(r"\buses 'sorry'\b|\bsorryAx\b|\bnative_decide\b.*\buses\b",
                         h.stdout + "\n" + h.stderr):
                raise ValueError("prohibited axiom/warning in compile output")
            if sha(src) != r["source_sha256"]:
                raise ValueError("source changed during compilation")
            r["objects"] = {p.name: sha(p) for p in
                            [obj, obj.with_suffix(".olean.server"), obj.with_suffix(".olean.private")]
                            if p.is_file()}
            r["passed"] = True
        except (OSError, ValueError) as e:
            r["passed"] = False
            r["error"] = str(e)
            f.write(f"\nERROR {e}\n")
    r["seconds"] = round(time.monotonic() - started, 3)
    return r


def run(lean, chosen, out, jobs, package_root, check_cache, mathlib_objects=None):
    started = time.monotonic()
    version, manifest, pin, src_paths, obj_paths, standard_src, standard = origins(lean, package_root, mathlib_objects)
    out.mkdir(parents=True, exist_ok=False)
    lanes = {n: allocate_lane(n, out, src_paths, obj_paths, standard_src, standard, check_cache)
             for n in chosen}
    for l in lanes.values():
        dump(l["dir"] / "inputs-verified.json", {
            "lane": l["lane"], "lean_version": version,
            "dependency_revisions": pin, "lake_manifest_sha256": sha(manifest),
            "lane_lock_sha256": sha(FORMAL / l["lane"] / "sources.lock.json"),
            "project_modules": len(l["modules"]), "direct_external_objects": l["external"],
            "historical_vendor_match_required": check_cache
        })
    files = {}
    passed, failed = defaultdict(int), defaultdict(int)
    ready = []
    for n, l in lanes.items():
        files[n] = (l["dir"] / "modules.jsonl").open("x", encoding="utf-8", newline="\n")
        for m, count in l["pending"].items():
            if count == 0:
                heapq.heappush(ready, (-l["levels"][m], n, m))
    active = {}
    print(f"Rebuilding {sum(len(l['modules']) for l in lanes.values())} owned modules, "
          f"{jobs} Lean subprocesses max, {version}", flush=True)
    try:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while ready or active:
                while ready and len(active) < jobs:
                    _, n, m = heapq.heappop(ready)
                    f = pool.submit(compile_module, lean, lanes[n], m)
                    active[f] = n, m
                ds, _ = wait(active, return_when=FIRST_COMPLETED)
                for f in ds:
                    n, m = active.pop(f)
                    row = f.result()
                    files[n].write(json.dumps(row, sort_keys=True) + "\n")
                    files[n].flush()
                    l = lanes[n]
                    if row["passed"]:
                        passed[n] += 1
                        if passed[n] % 20 == 0 or passed[n] == len(l["modules"]):
                            print(f"{n}: {passed[n]}/{len(l['modules'])} rebuilt", flush=True)
                        for t in l["reverse"][m]:
                            l["pending"][t] -= 1
                            if l["pending"][t] == 0:
                                heapq.heappush(ready, (-l["levels"][t], n, t))
                    else:
                        failed[n] += 1
                        print(f"{n}: FAIL {m}: {row.get('error')}", flush=True)
    finally:
        for f in files.values():
            f.close()
    result = {n: {
        "passed": passed[n] == len(l["modules"]) and not failed[n],
        "compiled_from_source": passed[n], "failed": failed[n],
        "blocked": len(l["modules"]) - passed[n] - failed[n],
        "owned_module_count": len(l["modules"]),
        "roots": l["data"]["roots"],
        "module_receipt_sha256": sha(l["dir"] / "modules.jsonl"),
    } for n, l in lanes.items()}
    for n, row in result.items():
        dump(lanes[n]["dir"] / "replay-summary.json", row)
    total_pass = all(x["passed"] for x in result.values())
    dump(out / "replay-summary.json", {
        "passed": total_pass, "replay_scope": "clean source rebuild of all owned modules; vendor objects reusable",
        "lean_version": version, "dependency_revisions": pin,
        "lake_manifest_sha256": sha(manifest),
        "lanes": result, "parallel_tasks": jobs,
        "seconds": round(time.monotonic()-started, 3),
    })
    print(f"{'PASS' if total_pass else 'FAIL'} all requested source builds", flush=True)
    return 0 if total_pass else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean", help="path or PATH name of the pinned Lean executable or elan shim")
    ap.add_argument("--packages", type=Path, default=FORMAL / ".lake" / "packages",
                    help="directory containing the pinned Lake dependency checkouts")
    ap.add_argument("--out", type=Path, required=True, help="must not exist; no previous owned objects allowed")
    ap.add_argument("--lane", choices=("all", *LANES), default="all")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--mathlib-objects", type=Path, help="optional complete alternate Mathlib object namespace")
    ap.add_argument("--check-historical-vendor", action="store_true",
                    help="require original Windows vendor object digests (not required for a fresh other-platform replay)")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    lean = shutil.which(args.lean)
    if lean is None:
        ap.error("could not find Lean")
    chosen = LANES if args.lane == "all" else [args.lane]
    return run(Path(lean).resolve(), chosen, args.out.resolve(), args.jobs,
               args.packages.resolve(), args.check_historical_vendor,
               args.mathlib_objects.resolve() if args.mathlib_objects else None)


if __name__ == "__main__":
    raise SystemExit(main())

