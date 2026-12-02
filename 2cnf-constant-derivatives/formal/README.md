# Lean verification

This directory contains two independent Lean proof-input closures, with the original module names:

| Lane | Source modules | Entry points |
| --- | ---: | --- |
| Hardness | 803 | [PaperMeasuredFinal](hard/src/PaperMeasuredFinal.lean), [ExpectHardV2](hard/src/ExpectHardV2.lean), [PathFibonacci](hard/src/PathFibonacci.lean) |
| Read twice | 156 | [ExpectReadTwoV2](readtwo/src/ExpectReadTwoV2.lean), importing [Public](readtwo/src/Public.lean) |

The two source and object roots must stay separate. Some modules have the same name in the two closures; in particular, the two versions of StackBlocks have different source hashes. Do not add the other lane's source or object directory to LEAN_PATH. Module totals count each isolated closure as built; they do not deduplicate modules shared by name or source.

## Reproduce

Use Python 3.11 or newer, Git, and Lean/Lake selected by [lean-toolchain](lean-toolchain) (v4.24.0, Lean commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b). The [Lake manifest](lake-manifest.json) locks Mathlib to f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and pins its transitive package checkouts. Run from this directory in a fresh checkout. With elan installed, both lean and lake select the pinned toolchain here.

    lean --version
    lake exe cache get
    python scripts/replay.py --out replay-clean-01 --jobs 4
    python scripts/audit_stored.py --lane hard --replay replay-clean-01 --out replay-audit-hard-01
    python scripts/audit_stored.py --lane readtwo --replay replay-clean-01 --out replay-audit-readtwo-01

Keep the checked-in manifest; do not run an unpinned dependency update. If the pinned Mathlib cache cannot be fetched, populate the same Lake dependencies from their pinned source using lake build "@mathlib/Mathlib:leanArts". This can take substantially longer. If only the BitVec cache entry is missing, first try lake exe cache get Mathlib.Data.BitVec, or rebuild just that pinned module and its dependencies with lake build "@mathlib/+Mathlib.Data.BitVec:olean". For the path-count proof, the pinned Mathlib cache must also include Mathlib.Data.Nat.Fib.Basic; use lake exe cache get Mathlib.Data.Nat.Fib.Basic if that module is missing. The replay driver accepts explicit --lean and --packages locations for an already provisioned matching toolchain. It doesn't need any precompiled object from this project or any other paper.

Each --out directory must not yet exist. By default both lanes are rebuilt. To build only one, pass --lane hard or --lane readtwo to the replay driver. For each owned module the driver verifies the full file SHA-256 and both the actual source imports and selected object imports against [the hardness lock](hard/sources.lock.json) or [the read-twice lock](readtwo/sources.lock.json). It uses single-threaded Lean and treats warnings as errors, building in dependency order. The script validates the Git revision of each external dependency. It records actual external direct-object hashes; matching a historical Windows object hash is optional for another host. The toolchain and pinned external Lake objects may be reused. This is a clean **project** replay, not a cold rebuild of Lean, Mathlib and every upstream dependency.

The driver writes per-module build receipts and keeps detailed diagnostics in the local output directory. It exits nonzero unless every requested source module compiled. The audit tool then rechecks that the inputs and all rebuilt objects match those receipts, including object parts where present. It reads every owned stored declaration (not just public theorem endpoints), and follows references in types, bodies, opaque proofs, recursor reductions, and constructor metadata. If a declaration name has multiple possible payloads in the import closure, it conservatively includes each. It fails on unresolved references, any project axiom declaration, or any reachable axiom outside propext, Classical.choice, and Quot.sound at their standard core owners. A module being compiled does not by itself establish semantic alignment with the paper; the relevant mathematical assumptions are written in the endpoint statements and the manuscript.

Audit results include receipt.json, declaration and module tables, and an import/object-identity table. Reproduced object hashes are tied to the corresponding run; portable acceptance rests on the pinned source and toolchain, successful reconstruction, and the audit. Host-local diagnostic logs are not needed to reproduce the publication evidence.
