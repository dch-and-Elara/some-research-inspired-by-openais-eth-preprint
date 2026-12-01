#!/usr/bin/env python3
"""Independently validate per-body inventory and the Lean 4.24 standard-axiom gate."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path

STD = {("Init.Core", "propext"), ("Init.Core", "Quot.sound"),
       ("Init.Prelude", "Classical.choice")}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()

def rows(path):
    with path.open(encoding="utf-8", newline="") as file:
        yield from csv.DictReader(file, delimiter="\t")

def axioms(value):
    if not value:
        return set()
    parts = [tuple(t.split(":", 1)) for t in value.split(";")]
    require(all(len(p) == 2 and all(p) for p in parts), f"invalid axiom field: {value}")
    require(parts == sorted(set(parts)), f"duplicate or unsorted axiom field: {value}")
    return set(parts)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--lean", required=True, type=Path)
    args = ap.parse_args()
    folder, lean = args.directory, args.lean.resolve()
    raw_file = folder / "receipt.json"
    receipt = json.loads(raw_file.read_bytes())
    require(receipt["unresolved_references"] == 0, "unresolved references")
    require(receipt["project_objects_recompiled"] == 0, "unexpected recompilation")
    require(digest(lean) == receipt["toolchain_executable_sha256"], "toolchain pin mismatch")
    for file, expected in receipt["report_sha256"].items():
        require(digest(folder / file) == expected, f"receipt file hash mismatch: {file}")
    for script, expected in receipt["auditor_sha256"].items():
        require(digest(Path(__file__).with_name(script)) == expected, f"auditor hash mismatch: {script}")
    items = list(rows(folder / "object-identities.tsv"))
    materials = {r["module"]: r for r in items}
    require(len(items) == len(materials) == receipt["object_modules_with_dependencies"],
            "object identity duplicate or count mismatch")
    counts = {}
    for row in rows(folder / "modules.tsv"):
        mod = row["module"]
        require(mod not in counts, f"duplicate module inventory {mod}")
        counts[mod] = (int(row["stored_declarations"]), int(row["stored_theorem_declarations"]))
        require(mod in materials and materials[mod]["owned"] == "1"
                and len(materials[mod]["olean_sha256"]) == 64, f"unverified project artifact {mod}")
    require(len(counts) == receipt["project_modules"], "project module count mismatch")
    require(set(counts) == {m for m, a in materials.items() if a["owned"] == "1"},
            "project module identity mismatch")
    require(set(counts) == set((folder / "root-modules.txt").read_text("utf-8").splitlines()),
            "root module identity mismatch")
    unique = set()
    totals, theorems, kinds = Counter(), Counter(), Counter()
    ordinals = defaultdict(set)
    union = set()
    for r in rows(folder / "declarations.tsv"):
        m, name, kind = r["module"], r["declaration"], r["kind"]
        key, i = (m, name), int(r["olean_ordinal_zero_based"])
        require(m in counts and key not in unique, f"duplicate or foreign row: {key}")
        require(i not in ordinals[m] and 0 <= i < counts[m][0], f"invalid stored ordinal {key}:{i}")
        ordinals[m].add(i)
        unique.add(key)
        totals[m] += 1
        theorems[m] += kind == "theorem"
        kinds[kind] += 1
        expect = set()
        for field, n in [("type", "type_references"), ("body", "body_references"),
                         ("metadata", "metadata_references")]:
            part = axioms(r[field + "_axiom_upper_bound"])
            require(int(r[n]) >= 0 and (not part or int(r[n]) > 0),
                    f"axiom component lacks references at {key}:{field}")
            expect |= part
        if kind == "axiom":
            expect.add(key)
        actual = axioms(r["axiom_upper_bound"])
        require(expect == actual, f"row/component axioms disagree at {key}")
        union |= actual
    require(all((totals[m], theorems[m]) == counts[m] for m in counts), "module totals disagree")
    require(len(unique) == receipt["declarations"] and kinds["theorem"] == receipt["theorem_declarations"]
            and kinds["axiom"] == receipt["direct_project_axioms"] and dict(kinds) == receipt["declaration_kinds"],
            "aggregate counts disagree with declaration rows")
    require(sorted(union) == list(map(tuple, receipt["axiom_upper_bound_module_and_name"])),
            "union disagrees with declaration rows")

    # Authenticate the allowed module/name pairs against exact bundled Lean objects.
    # The pre-check initially used different source module names for the same three
    # standard axioms; this gate uses Lean 4.24's actual compiled module identities.
    base = lean.parent.parent
    anchors = {}
    for module, name in sorted(union & STD):
        obj = base / "lib" / "lean" / Path(*module.split(".")).with_suffix(".olean")
        material = materials[module]
        for suffix, key in [("", "olean_sha256"), (".server", "server_sha256"),
                            (".private", "private_olean_sha256")]:
            require(not material["owned"] == "1"
                    and digest(obj.with_name(obj.name + suffix)) == material[key],
                    f"standard axiom provider not the pinned bundled artifact: {module}{suffix}")
        src = base / "src" / "lean" / Path(*module.split(".")).with_suffix(".lean")
        lines = src.read_text("utf-8").splitlines()
        if name == "Quot.sound":
            require(lines[1742].strip() == "namespace Quot" and lines[1760].startswith("axiom sound :"),
                    "unexpected Lean 4.24 source for Quot.sound")
            line = 1761
        else:
            prefix = ("axiom propext " if name == "propext" else "axiom Classical.choice ")
            matching = [i for i, s in enumerate(lines, 1) if s.startswith(prefix)]
            require(len(matching) == 1, f"missing standard Lean axiom source for {name}")
            line = matching[0]
        anchors[name] = {"source_module": module, "source_line": line, "source_sha256": digest(src),
                         "object_sha256": material["private_olean_sha256"]}
    disallowed = sorted(union - STD)
    passed = not disallowed and kinds["axiom"] == 0
    verified = dict(receipt)
    verified.update({
        "passed": passed,
        "untrusted_axioms": disallowed,
        "validation": "independent per-body inventory recomputation and pinned Lean 4.24 standard axiom gate",
        "policy_precheck_passed": receipt["passed"],
        "policy_precheck_untrusted_axioms": receipt["untrusted_axioms"],
        "pinned_standard_axioms": anchors,
        "precheck_receipt_sha256": digest(raw_file),
        "trust_verifier_sha256": digest(Path(__file__).resolve()),
    })
    with (folder / "receipt-final.json").open("x", encoding="utf-8", newline="\n") as file:
        json.dump(verified, file, ensure_ascii=False, sort_keys=True, indent=2)
        file.write("\n")
    print(json.dumps({"passed": passed, "scope": receipt["scope"], "modules": len(counts),
                      "declarations": len(unique), "theorems": kinds["theorem"],
                      "union": sorted(union), "unexpected_axioms": disallowed,
                      "final_receipt_sha256": digest(folder / "receipt-final.json")}, sort_keys=True))
    return int(not passed)

if __name__ == "__main__":
    raise SystemExit(main())

