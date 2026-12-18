-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
public import BoseHubbard.Defs.Grid

/-!
# Theorem A, as a proposition

`TheoremAClaim` is the statement of Theorem A (condensation at low filling). It is used as an
explicit hypothesis by the proved deduction of Corollary C; it is not proved here.
`TheoremAFiniteClaim` is its case `U < ∞`, `T > 0`; the passage from it to the hard core and to
zero temperature is a separate deduction. `TheoremAPrimeClaim` is Theorem A′ (the lower bound on
every pair of distinct cells of the grid of Section 4.2) and `TheoremAPrimeFiniteClaim` its case
`U < ∞`, `T > 0`. None of these four propositions is proved here.

For every `U₀ > 0` there are `ρ_* > 0` and `c_* > 0` and, for each `0 < ρ < ρ_*`, a volume `L₀` such
that for every `U ∈ [U₀, ∞]`, every `L ≥ L₀`, every `N` with `ρ/2 ≤ N/L³ ≤ 2ρ` and every temperature
`0 < T ≤ T_*(ρ) = ρ / log (1/ρ)`, the condensate fraction is at least `c_*`; and the same holds at
`T = 0` in every ground vector.
-/

@[expose] public section

namespace BoseHubbard

open scoped ENNReal

/-- The statement of Theorem A. -/
def TheoremAClaim : Prop :=
  ∀ U₀ : ℝ, 0 < U₀ → ∃ ρstar : ℝ, 0 < ρstar ∧ ∃ cstar : ℝ, 0 < cstar ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρstar → ∃ L₀ : ℕ,
      ∀ U : ℝ≥0∞, ENNReal.ofReal U₀ ≤ U → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
        ρ / 2 ≤ (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 ≤ 2 * ρ →
        (∀ T : ℝ, 0 < T → T ≤ tempCeiling ρ → cstar ≤ condensateFraction U L N T) ∧
        (∀ ψ : Config U L N → ℂ, IsGroundVector (hamiltonian U L N) ψ →
          cstar ≤ groundCondensateFraction U L N ψ)

/-- Theorem A restricted to finite repulsions `U ∈ [U₀, ∞)` and positive temperatures, the case
that the proof of Theorem A establishes first (Section 6, before "Hard core and zero
temperature"). -/
def TheoremAFiniteClaim : Prop :=
  ∀ U₀ : ℝ, 0 < U₀ → ∃ ρstar : ℝ, 0 < ρstar ∧ ∃ cstar : ℝ, 0 < cstar ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρstar → ∃ L₀ : ℕ,
      ∀ U : ℝ, U₀ ≤ U → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
        ρ / 2 ≤ (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 ≤ 2 * ρ →
        ∀ T : ℝ, 0 < T → T ≤ tempCeiling ρ → cstar ≤ condensateFraction (ENNReal.ofReal U) L N T

/-- The average `(|a| |b|)⁻¹ ∑_{y ∈ a, z ∈ b} γ^{(1)}_{N,L,T}(y, z)` of the one-particle density
matrix over two cells, at temperature `T > 0` (real part; the quantity is real). -/
noncomputable def cellPairAverage (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) (a b : Finset (Site L)) : ℝ :=
  (∑ y ∈ a, ∑ z ∈ b, oneBody U L N T y z).re / ((a.card : ℝ) * b.card)

/-- The same average in a ground vector `ψ` (temperature `0`). -/
noncomputable def groundCellPairAverage (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (ψ : Config U L N → ℂ)
    (a b : Finset (Site L)) : ℝ :=
  (∑ y ∈ a, ∑ z ∈ b, groundOneBody U L N ψ y z).re / ((a.card : ℝ) * b.card)

/-- The statement of Theorem A′: for each `U₀ > 0` there are `K, c, ρ_* > 0` and, for each
`0 < ρ < ρ_*`, a volume `L₀` such that for `L ≥ L₀`, `ρ/2 ≤ N/L³ ≤ 2ρ`, `U ∈ [U₀, ∞]` and
`0 ≤ T ≤ T_*(ρ)`, every two distinct cells `a, b` of the rounded grid of Section 4.2 (with this
`K`) satisfy `(|a| |b|)⁻¹ ∑_{y ∈ a, z ∈ b} γ^{(1)}(y, z) ≥ c ρ` (at `T = 0` in every ground vector). -/
def TheoremAPrimeClaim : Prop :=
  ∀ U₀ : ℝ, 0 < U₀ → ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ, 0 < c ∧ ∃ ρstar : ℝ, 0 < ρstar ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρstar → ∃ L₀ : ℕ,
      ∀ U : ℝ≥0∞, ENNReal.ofReal U₀ ≤ U → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
        ρ / 2 ≤ (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 ≤ 2 * ρ →
        ∀ a b : Fin 3 → Fin (gridCount L ρ K), a ≠ b →
          (∀ T : ℝ, 0 < T → T ≤ tempCeiling ρ →
            c * ρ ≤ cellPairAverage U L N T (gridCell L (gridCount L ρ K) a)
              (gridCell L (gridCount L ρ K) b)) ∧
          (∀ ψ : Config U L N → ℂ, IsGroundVector (hamiltonian U L N) ψ →
            c * ρ ≤ groundCellPairAverage U L N ψ (gridCell L (gridCount L ρ K) a)
              (gridCell L (gridCount L ρ K) b))

/-- Theorem A′ restricted to finite repulsions `U ∈ [U₀, ∞)` and positive temperatures. -/
def TheoremAPrimeFiniteClaim : Prop :=
  ∀ U₀ : ℝ, 0 < U₀ → ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ, 0 < c ∧ ∃ ρstar : ℝ, 0 < ρstar ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρstar → ∃ L₀ : ℕ,
      ∀ U : ℝ, U₀ ≤ U → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
        ρ / 2 ≤ (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 ≤ 2 * ρ →
        ∀ a b : Fin 3 → Fin (gridCount L ρ K), a ≠ b →
          ∀ T : ℝ, 0 < T → T ≤ tempCeiling ρ →
            c * ρ ≤ cellPairAverage (ENNReal.ofReal U) L N T (gridCell L (gridCount L ρ K) a)
              (gridCell L (gridCount L ρ K) b)

end BoseHubbard
