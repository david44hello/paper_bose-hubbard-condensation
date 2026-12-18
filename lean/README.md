# Lean proofs: Bose–Einstein Condensation Proved in the 3D Bose–Hubbard Model at Low Filling and Temperature for Every On-Site Repulsion

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bose-hubbard-condensation).

Lean 4 proves selected results of the paper. Theorem A, Theorem A′ and Corollary 8.1 are not proved here: they rest on Feynman–Kac path-measure estimates for continuous-time lattice random walks, which are not formalized. Theorem A and Theorem A′ are stated exactly in Lean, and the deductions that the paper draws from them, or that lead to them, are proved with the needed case as an explicit hypothesis. Lean reports only its three standard axioms for every theorem, and there are no custom axioms; each theorem's hypotheses are listed in its statement.

- **Remark 2.1, the planar route bound**, on `ℤ²` and on square discrete tori, for every law on routes whose steps have sup-norm at most one, with its exponential lower bound.
- **Corollary C, the identification** of hard-core bosons with the spin-½ XY model on a magnetization sector, and **the deduction of Corollary C from Theorem A**.
- **Theorem A and Theorem A′, hard core and zero temperature**: their bounds for finite repulsion and positive temperature imply the full statements. Not printed in the paper: the finite case of Theorem A′ implies the finite case of Theorem A, so Theorem A, Theorem A′ and Corollary C all follow from that one case.
- **Steps of the proofs**: the last Cauchy–Schwarz step of Theorem A, the connectivity of hard-core configurations, and the trial-state bound `F_j ≤ 6j(j − 1)/(V − 1)` of Corollary 8.1.

What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 12 distinct declarations across 12 mapped rows (5 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
