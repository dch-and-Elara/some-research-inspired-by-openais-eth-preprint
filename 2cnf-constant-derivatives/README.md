# Width Lower Bounds for Bounded Constant Derivatives on 2CNF

Chuhang Ding, Peking University.

This paper studies whether there is a nonempty set of at most $K$ variables for which the parity of satisfying completions is constant for every assignment to the other variables. It is not the ordinary 2-SAT satisfiability problem.

- [Paper (PDF)](paper.pdf)
- [TeX source](paper.tex) and [formal verification section](verification.tex)
- [Theorem crosswalk and verification scope](VERIFICATION.md), including both exact integer counts in Lemma 3
- [Lean source and rebuild instructions](formal/)
- [Clean rebuild and declaration-audit summary](formal/verification/summary.json)

The paper proves a conditional doubly exponential width lower bound for each target bit, on positive unit-free 2CNF and on signed bipartite read-three 2CNF of any prescribed fixed girth. It also gives polynomial-time algorithms on read-two inputs without a supplied decomposition. The lower bounds use the original $\mathsf{NP}\not\subseteq\mathsf{SUBEXP}$ assumption.

The general-width upper bound is due to [Sheshadri and Smirnov, v1](https://arxiv.org/abs/2611.00289v1), Theorem 6.3 and Appendix E. It is cited in the paper, not included among this project's formalized results.
