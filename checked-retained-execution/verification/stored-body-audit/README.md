# Stored-proof-body axiom audit of the R119 routes

The retained R119 Main and Binary build objects were reused without recompiling project modules. Each published receipt records its own project scope; the counts are **stored entries**, not distinct names or a combined count across the two routes.

| Route | Project modules | Declaration entries | Theorem entries |
| --- | ---: | ---: | ---: |
| [Main](main/receipt-final.json) | 3,136 | 62,112 | 32,733 |
| [Binary](binary/receipt-final.json) | 1,483 | 32,320 | 16,946 |

For each stored row the audit starts from its actual type, proof/value and relevant kernel metadata. A reference resolves conservatively to every same-name candidate in the original module and its import closure, without collapsing proofs in a merged environment. A fixed point computes the per-row axiom upper bounds. The two final receipts report no unresolved references, no project-declared axioms, no sorryAx and only the standard Lean axioms: propext, Quot.sound and Classical.choice.

The earlier R119 audit and rebuild receipts remain unchanged as historical records. This audit does not extend the R119 counts to current modules documented and audited separately in [the formal project README](../../formal/README.md).

## Replaying the audit

Use the Lean executable from the exact historical Lean 4.24.0 Windows toolchain and the matching preserved R119 replay root for the chosen route. From this directory, with REPO the repository root, REPLAY the preserved replay root and OUTPUT an empty output folder, run:

```text
python stored_audit_final.py main --repo REPO --replay REPLAY --lean LEAN --output OUTPUT
python verify_stored_audit.py OUTPUT --lean LEAN
```

Use binary in place of main for the other route. Each route's declarations.tsv, modules.tsv, object-identities.tsv and imports.tsv are hashed inside the final receipt. The original runner and precheck receipt are retained as evidence; the corrected runner and independent validator use the standard axiom locations of the pinned toolchain.
