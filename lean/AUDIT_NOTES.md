# Notes for readers

## Remark 2.1: last visits in place of loop erasure

The printed proof erases loops, so that the routes become simple, and then counts ordered `k`-subsets of common vertices through the prefix sums `Q_k`. The Lean proof does not erase loops. It orders the distinct vertices of a route by their last visit: a set of vertices is visited by a route in exactly one such order, also when the route has loops, and after the last visit to a vertex `z` that is at sup-distance at least `R` from `b`, the route still crosses every sup-shell around `z` up to radius `R`, at later last-visit times. The proof then runs an induction on `k` directly on the exponential moment of the common suffix of the two routes, for a finite sub-law; Cauchy–Schwarz over each shell (at most `8r` vertices) gives the factor `H_R/8`. Finite restrictions exhaust the law, so the bound also holds when the moment is infinite. Internally the proof uses `kR ≤ n` in place of `2kR ≤ n`. On the torus every positive shell has at most `8r` vertices for every side length.

## Hard-core connectivity: transfers along coordinates

The printed proof fixes a spanning tree of the torus and fills the target set from its leaves inward. The Lean proof transfers one particle between two arbitrary sites by concatenating unit transfers along a coordinate path: at an occupied intermediate site it first moves that site's particle onwards, at a vacant one it first fills it, so that every intermediate occupation is restored at the end. Moving particles from surplus sites to missing ones then joins any two configurations with the same number of particles.

## The last step of Theorem A

The Cauchy–Schwarz step is proved for measures in `[0, ∞]`: `ν(Ω) = ∫ dν/dμ dμ`, and Hölder's inequality with exponents `2, 2` applied to `1 · dν/dμ` gives `ν(Ω)² ≤ μ(Ω) ∫ (dν/dμ)² dμ`. No integrability hypothesis is needed, and the cases `C = 0` and `C = ∞` need no separate treatment.

## Corollary C

The identification sends a spin configuration with `N` up spins to the set of its up sites. Under it the XY block on the sector is the hard-core Hamiltonian minus `6N` times the identity. The deduction relabels the matrices along this bijection (the matrix exponential, the trace and the ground vectors commute with relabelling) and uses that adding a multiple of the identity to `H` multiplies `e^{−H/T}` by a positive scalar, which cancels in the Gibbs ratio and does not change the ground vectors.

## Theorem A, hard core and zero temperature: no Feynman–Kac formula

The paper passes to `U = ∞` through the monotone convergence of the Feynman–Kac weights and to `T = 0` through the positivity of the semigroup on the connected configuration graph. The Lean proof uses neither path measures nor a Feynman–Kac formula. For `U → ∞` at fixed `N`, `L` and `T`, it works with the inverse of the shifted Hamiltonian: the rows of configurations with an occupation at least two at some site are rescaled, and the limiting inverse is the inverse of the shifted hard-core Hamiltonian, extended by zero; the continuous functional calculus then gives the convergence of the heat operators and of the Gibbs averages. For `T → 0`, the off-diagonal entries of the Hamiltonian are nonpositive and connect the occupation basis (for `U = ∞` by the connectivity above, with `N < L³`); taking entrywise absolute values maps a ground vector to a ground vector, so a ground vector with a zero entry vanishes, and the ground state is unique up to a scalar. A finite spectral sum, shifted by the lowest eigenvalue, then gives the convergence of the Gibbs averages to the ground-vector expectation. The density threshold is taken at most `1/4`, so that `N ≤ 2ρL³ < L³`.

## The trial-state bound

The variational step uses the spectral theorem: `Tr e^{−H/T} = ∑ e^{−λ_i/T}`, and if `⟨ψ, Hψ⟩ ≤ E ⟨ψ, ψ⟩` for some nonzero `ψ` then some eigenvalue is at most `E`, so `F ≤ E`. The trial vector is the indicator of the configurations with no doubly occupied site, which correspond to the `j`-subsets of sites. Its interaction energy is zero. For `j = 0` both expectation values below vanish. For `j ≥ 1` the counts are as follows: `⟨ψ, n_x ψ⟩ = C(V − 1, j − 1)`, `⟨ψ, a_x^† a_y ψ⟩ = C(V − 2, j − 1)` for `x ≠ y`, and `⟨ψ, ψ⟩ = C(V, j)`; the identity `V(V − 1)(C(V − 1, j − 1) − C(V − 2, j − 1)) = j(j − 1) C(V, j)` gives `6j(j − 1)/(V − 1)`. The positivity of `U` is not used.

## From cells to the condensate

This implication is not printed in the paper. Summing `γ^{(1)}(y, z)` over all pairs of sites groups the pairs by cells: pairs of distinct cells contribute at least `cρ |a| |b|` each, and pairs within one cell contribute a nonnegative amount; on large grids every cell has at most half of the sites, so `∑_{a ≠ b} |a| |b| ≥ V²/2`, and the condensate fraction is at least `cρV/(2N) ≥ c/4`.

## Generality

Several statements are proved in more generality than the paper needs: Remark 2.1 for any route law whose steps have sup-norm at most one, on `ℤ²` and on square discrete tori of every side length; the Cauchy–Schwarz step for any finite measure and any σ-finite measure absolutely continuous with respect to it; hard-core connectivity for every `L ≥ 1`; the trial-state bound for every `U ∈ (0, ∞]`, every `L ≥ 3`, every `j ≤ L³` and every `T > 0`. The zero-temperature parts of Theorem A and of Corollary C are stated for every ground vector, which includes the unique ground state of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
