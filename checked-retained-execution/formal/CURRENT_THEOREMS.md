# Current Paper 6 Lean statements

## C1: local-table universality

- [Compiler and correctness](sources/main/P6C1NativeCompiler.lean): `Paper6.C1.local_table_universality`, `Paper6.C1.original_f1_uncontracted_c1`, and `Paper6.C1.original_oriented_pin_c1`.
- [Charged execution](sources/main/P6C1LinearBounds.lean): `Paper6.C1.run_preloaded_correct_and_cost` certifies the same preloaded data, actual shared register execution and its resource bound. The fee counts legal raw queries and arithmetic gates, not the bit cost of constructing the underlying source table.
- [Modular reduction](sources/main/P6C1DualRailReduction.lean) identifies the same instruction sequence over naturals and modulo (2^p). Zero and one remain distinct for (p>0).
- [Actual source fixtures](sources/main/P6C1NativeCompilerFixtures.lean) read the printed F1 entries and execute the same cached register evaluator.

## J8: sign-independent full-precision observations

- [General roster](sources/main/J8R120PublicFullRoster.lean): `J9R20SameFile.same_public_full_roster_decodes_all_signs` establishes recovery at full precision for the fixed public modes and arbitrary legal rosters and submenus; the public chosen-representative observations agree with the actual completed words.
- [Printed addresses](sources/main/J8R120DirectPrinted.lean): `J9R20SameFile.fixed_printed_full_roster_decodes_all_signs` chooses actual printed indices before the sign input and counts (N(p_t+1)) requests.
- [Source graph](sources/main/J8R120GraphPack.lean): `J9R21Implication.cubic_graph_implication_fixed_full_J8` instantiates the full-precision result on the literal four-clone construction with the original entry precision (4N+1) and wire count (24N). No bound on the cost of evaluating an arbitrary slot follows from the number of addresses.

## Native acquisition and same-layout statements

- [Joint native acquisition](sources/main/P6JointActualPartitions.lean), `P6Joint.actual_singleton_eq_partitions`, and the [pool-to-receiver bridge](sources/main/P6JointPhysicalPool.lean), `P6Joint.physicalPool_same_10M_receipt`, concern the same singleton receipt and its finite-precision projection, with supplied contraction plans and weights. The [diagonal-page theorem](sources/main/P6ActualDiagonalSource.lean) concerns the tabulated factor support on that route under the stated guards.
- [Same-layout low erasure and high recovery](sources/main/P6JointWorld.lean), `Paper6JointSeating.cubic_graph_same_certified_layout`, establishes both claims for the same legal four-clone layout under the stated precision and load hypotheses. It does not give a cheap acquisition algorithm for an arbitrary completed slot.

## Exact capacities and the J6 reduction

See the [capacity and completed-slot oracle crosswalk](../THEOREMS.md#algebraic-capacity-and-the-completed-slot-oracle) for the U4 minimum-loss, separation-width, large-residue jet, and J6 deterministic field-search and metered reduction declarations. The J6 oracle reduction and the two retained executions in Appendix O have different hypotheses and account for different costs.

## Reproduction

The current files are registered in the same Main source plan by [current-main.json](current-main.json), leaving the original R119 plan and historical receipts unchanged. Use the existing pinned replay driver:

```sh
python3 -B replay.py verify
python3 -B replay.py replay main rebuilt-current --mathlib mathlib \
  --target P6C1NativeCompilerFixtures \
  --target P6C1DualRailReduction \
  --target J8R120PublicFullRoster \
  --target J8R120GraphPack
```

To replay the native acquisition and same-layout endpoints from the same source plan:

```sh
python3 -B replay.py replay main rebuilt-native --mathlib mathlib \
  --target P6JointActualPartitions \
  --target P6JointPhysicalPool \
  --target P6ActualDiagonalSource \
  --target P6JointWorld
```

The historical evidence is split across the [C1/J8 rebuilt modules and all-declaration audits](evidence/current-main-replay.json), [native acquisition replay](../supplements/joint-native-acquisition/audit/), and [same-layout replay](../supplements/same-layout-native-receipts/audit/replay.json). The latter two record strict module recompiles and the named checks for those routes. Each used previously verified prerequisites, not a new cold rebuild of the historical R119 base. The target commands above build the named import closures; neither is a whole-project all-declaration audit.

