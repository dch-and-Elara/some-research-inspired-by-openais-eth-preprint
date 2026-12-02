# Theorem crosswalk

The source highlights refer to checked declarations. The manuscript additionally gives the mathematical argument in readable form.

| Claim | Lean endpoint(s) | Scope |
| --- | --- | --- |
| Theorem 1, positive unit-free 2CNF | `ExpectHardV2`: `WidthPaper.IndependentCNFAcceptance.pos_zero`, `.pos_one` | Both targets; supplied path/tree width; decision and exact minimum nonempty certificate, including no certificate. |
| Theorem 1, signed bipartite read-three 2CNF | `ExpectHardV2`: `WidthPaper.IndependentCNFAcceptance.signed_zero`, `.signed_one` | Both targets; supplied path/tree width; decision and exact minimum; exactly one negative occurrence, unit-free, and any fixed primal girth bound. |
| Theorem 1, measured source reduction | `ExpectHardV2`: `positive_source`, `signed_source` | For each language with a polynomial-time verifier in the formal machine model, a fixed program starts with a raw word and emits the full encoded target instance and a valid decomposition of logarithmic width. Within the composition, the SAT3 emitter produces canonical data; this does not assert that the isolated signed stage validates arbitrary malformed SAT3 bytes. |
| Theorem 2, both read-two decisions | `ExpectReadTwoV2`: `WidthPaper.IndependentCNFReadTwo.zero`, `.one` | Each fixed program starts from a raw word, rejects inputs outside the encoded read-two language, and runs within $608269662000000138310401(\ell+2)^3$ steps. No decomposition is supplied. |
| Lemma 3, exact positive-path counts | `PathFibonacci`: `CNFCompiler.path_satisfying_count`, `CNFCompiler.path_pinned_satisfying_count` | Counts satisfying assignments over the actual path clause list, including the integer count with one specified vertex set to zero. `PathProtection` separately proves the parity and budget conclusions used in the reduction. |
| Cited general-width upper bound | Sheshadri–Smirnov, [Theorem 6.3 and Appendix E](https://arxiv.org/html/2611.00289v1#A5) | External; not claimed as checked by this development. |

The manuscript's width parameter is the width of the supplied decomposition. The prover does not search for an optimal decomposition. The manuscript uses bags as sets and encodes them without duplicate labels; the reductions emit such bags. Lean also admits redundant lists, which are charged by list length. Removing duplicates preserves the decomposition and cannot increase its width. The complexity hypothesis in Theorem 1 is explicit, not a Lean axiom. Theorem 2 does not assume that hypothesis.

The Lean projects for the hardness and read-two proofs are isolated: a historical module named `StackBlocks` has different source in the two proof closures. Their object search paths must not be combined. The formal projects pin Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Release replay and axiom audit

| Isolated proof project | Modules rebuilt from source | Stored declarations | Lean theorem declarations |
| --- | ---: | ---: | ---: |
| Hardness | 803 | 22,193 | 13,846 |
| Read-two algorithm | 156 | 5,380 | 3,497 |
| Total, without cross-project deduplication | 959 | 27,573 | 17,343 |

The current hardness lane was rebuilt in two phases: its original closure was rebuilt from source into an empty directory, and the path-count module was rebuilt against the resulting hash-verified objects. The read-two lane is unchanged and retains its earlier empty-root replay and audit receipt, which records the auditor version used for that run. The toolchain and pinned external build objects were reused. The declaration audit found only `propext`, `Quot.sound`, and `Classical.choice`; no `sorryAx`, project-defined axioms, or unresolved references. [Machine-readable summary](formal/verification/summary.json) · [Hardness audit](formal/verification/hard/audit/receipt.json) · [Read-two audit](formal/verification/readtwo/audit/receipt.json) · [Record hashes](formal/verification/SHA256SUMS.txt).
