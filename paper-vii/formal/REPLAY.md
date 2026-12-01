# Lean sources and replay evidence

- Lean **4.24.0**, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; package pins are in [mathlib-lake-manifest.json](mathlib-lake-manifest.json). The successful replay used the Windows dependency overlay described in the build manifest, not a fresh independent upstream rebuild.
- Use a separate checkout of these source files. Use an empty project object directory, with the pinned Mathlib/package objects in the dependency path. Compile the modules under [`Legacy/`](Legacy/) from that root and the `Paper7.*` modules from `paper-vii/formal`, in import order with `-DwarningAsError=true`, resolving compiled project objects ahead of compiled dependency objects. The Windows evidence directory's `compile/manifest.json` lists exact module hashes; machine-local paths in historical evidence must be adapted to a new environment.
- The Windows evidence directory contains its subsequent seven strict all-declaration shards and aggregation. The terminal audit result is `final/strict_audit_receipt.json`; the seven raw audit shards are published in `audit/`. The aggregation keys generated records by their owning module and printed name.
- The 8,878 frozen baseline project modules match the [Windows build manifest](../verification/windows/compile/manifest.json) byte for byte. The current Lake project also contains the integrated section proofs, which have their own replay records. The §30.14 count-and-packet audit has a [two-target recipe](../verification/claims/30-14-chronological-execution/README.md#build-and-audit).

See [Lean declarations by section](../verification/claims/README.md) for the remaining source roots and their measured replay scopes.
