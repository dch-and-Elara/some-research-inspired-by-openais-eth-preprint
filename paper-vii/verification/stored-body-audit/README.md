# Stored-proof-body axiom audit of the frozen baseline

This audit checked the 8,878 original project objects from the [frozen Windows replay](../windows/compile/compile.jsonl) without rebuilding them. Each project object and its corresponding published source matched its recorded SHA-256. The counts are 189,449 stored declarations and 113,846 stored theorem entries. They include internal generated entries and do not count distinct names or distinct mathematical results.

The auditor reads the type, proof/value and relevant kernel metadata for every stored declaration. It follows each reference conservatively to every compatible-name candidate within the originating module's own import closure and iterates to a fixed point. This yields a per-row upper bound on the original proof's transitive axiom dependencies, without collapsing homonymous stored proof bodies. The [final receipt](baseline/receipt-final.json) reports only propext, Quot.sound and Classical.choice, zero unresolved references, zero project-declared axioms and no sorryAx.

The earlier merged-environment audit is kept as historical evidence. The frozen scope excludes separately audited [current endpoints](../CURRENT_ENDPOINTS.md).

## Replaying the audit

With the exact historical Lean 4.24.0 executable, the repository root REPO, the frozen Windows clean replay root REPLAY, and an empty output folder OUTPUT:

```text
python stored_audit_final.py paper7 --repo REPO --replay REPLAY --lean LEAN --output OUTPUT
python verify_stored_audit.py OUTPUT --lean LEAN
```

The audit does not write into the replay root or change the project source. The result tables and exact source/object evidence are recorded in the final receipt.
