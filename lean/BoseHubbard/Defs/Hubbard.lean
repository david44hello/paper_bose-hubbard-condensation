-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Bose–Hubbard model on the discrete torus

* `Site L` is `Λ_L = (ℤ/Lℤ)³`; `nbrs x` is the set of nearest neighbours `x ± e_i` of `x` other
  than `x` itself (six distinct sites when `L ≥ 3`).
* For a repulsion `U ∈ (0, ∞]` (a value of `ℝ≥0∞`), `Config U L N` indexes the occupation basis of
  the `N`-particle bosonic sector: multisets of `N` sites, the multiplicity of `x` being the
  occupation number `n_x`. For `U = ∞` (hard core) only configurations with `n_x ∈ {0, 1}` are kept.
* `hop U L N x y` is the matrix of `a_x^† a_y` in this basis (for `U = ∞` compressed to the
  hard-core space, as the constraint prescribes); `hop U L N x x` is the number operator `n_x`.
  Columns are the input configuration: `hop U L N x y s' s = ⟨s'| a_x^† a_y |s⟩`, which for `x ≠ y`
  is `√(n_y(s)) √(n_x(s'))` when `s'` is `s` with one particle moved from `y` to `x`, and `0` else.
* `hamiltonian U L N` is
  `H = ∑_{{x,y} bond} (-a_x^† a_y - a_y^† a_x + n_x + n_y) + (U/2) ∑_x n_x (n_x - 1)`, written as
  the sum over directed bonds `∑_x ∑_{y ∈ nbrs x} (n_x - a_x^† a_y)` (each unordered bond appears
  twice). For `U = ∞` the interaction term is absent (`U.toReal = 0`); it vanishes on the hard-core
  space anyway.
* `gibbsExpect H A T` is `Tr (e^{-H/T} A) / Tr e^{-H/T}`, the Gibbs expectation at temperature
  `T > 0`. `IsGroundVector H ψ` says that `ψ ≠ 0` minimizes the Rayleigh quotient of `H`, and
  `groundExpect A ψ` is `⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩`.
* `oneBody U L N T x y` is the one-particle density matrix `γ^{(1)}(x, y) = ⟨a_y^† a_x⟩`, and
  `condensateFraction U L N T` is `⟨u_0, γ^{(1)} u_0⟩ / N = (L³ N)⁻¹ ∑_{x,y} γ^{(1)}(x,y)` with
  `u_0 = L^{-3/2} 1`; both are real, and the real part is taken. The `ground…` versions use a ground
  vector in place of the Gibbs state (temperature `T = 0`).
-/

@[expose] public section

namespace BoseHubbard

open Matrix
open scoped ENNReal

/-- The discrete torus `Λ_L = (ℤ/Lℤ)³`. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L

/-- The site `x + s e_i`. -/
def shift {L : ℕ} (x : Site L) (i : Fin 3) (s : ZMod L) : Site L := Function.update x i (x i + s)

/-- The nearest neighbours `x ± e_i` of `x`, other than `x` itself. -/
def nbrs {L : ℕ} [NeZero L] (x : Site L) : Finset (Site L) :=
  ((Finset.univ : Finset (Fin 3 × Bool)).image
    fun p => shift x p.1 (if p.2 then 1 else -1)).erase x

/-- The occupation basis of the `N`-particle bosonic sector at repulsion `U ∈ (0, ∞]`. -/
abbrev Config (U : ℝ≥0∞) (L N : ℕ) : Type :=
  {s : Sym (Site L) N // U = ⊤ → (s : Multiset (Site L)).Nodup}

/-- The occupation number `n_x` of a configuration. -/
def occ {U : ℝ≥0∞} {L N : ℕ} (s : Config U L N) (x : Site L) : ℕ :=
  Multiset.count x (s.1 : Multiset (Site L))

/-- The matrix of `a_x^† a_y` on the `N`-particle sector (compressed to the hard-core space when
`U = ∞`); for `x = y` it is the number operator `n_x`. -/
noncomputable def hop (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (x y : Site L) :
    Matrix (Config U L N) (Config U L N) ℂ :=
  fun s' s =>
    if x = y then (if s' = s then (occ s x : ℂ) else 0)
    else if (s'.1 : Multiset (Site L)) + {y} = (s.1 : Multiset (Site L)) + {x} then
      ((Real.sqrt (occ s y) * Real.sqrt (occ s' x) : ℝ) : ℂ)
    else 0

/-- The Bose–Hubbard Hamiltonian `H^U_{N,L}`. -/
noncomputable def hamiltonian (U : ℝ≥0∞) (L N : ℕ) [NeZero L] :
    Matrix (Config U L N) (Config U L N) ℂ :=
  (∑ x : Site L, ∑ y ∈ nbrs x, (hop U L N x x - hop U L N x y)) +
    ((U.toReal / 2 : ℝ) : ℂ) • ∑ x : Site L, hop U L N x x * (hop U L N x x - 1)

/-- The Gibbs expectation `Tr (e^{-H/T} A) / Tr e^{-H/T}` at temperature `T > 0`. -/
noncomputable def gibbsExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ)
    (T : ℝ) : ℂ :=
  trace (NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • H) * A) / trace (NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • H))

/-- `ψ ≠ 0` is a ground vector of `H`: it minimizes the Rayleigh quotient `⟨φ, H φ⟩ / ⟨φ, φ⟩`. -/
def IsGroundVector {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∀ φ : ι → ℂ,
    (star ψ ⬝ᵥ (H *ᵥ ψ)).re * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ (H *ᵥ φ)).re * (star ψ ⬝ᵥ ψ).re

/-- The expectation `⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩` in the vector state of `ψ`. -/
noncomputable def groundExpect {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ :=
  (star ψ ⬝ᵥ (A *ᵥ ψ)) / (star ψ ⬝ᵥ ψ)

/-- The one-particle density matrix `γ^{(1)}_{N,L,T}(x, y) = ⟨a_y^† a_x⟩` of the canonical Gibbs
state at temperature `T > 0`. -/
noncomputable def oneBody (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) (x y : Site L) : ℂ :=
  gibbsExpect (hamiltonian U L N) (hop U L N y x) T

/-- The condensate fraction `⟨u_0, γ^{(1)} u_0⟩ / N` at temperature `T > 0`. -/
noncomputable def condensateFraction (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) : ℝ :=
  (∑ x : Site L, ∑ y : Site L, oneBody U L N T x y).re / ((L : ℝ) ^ 3 * N)

/-- The one-particle density matrix `⟨ψ, a_y^† a_x ψ⟩ / ⟨ψ, ψ⟩` in a ground vector `ψ`. -/
noncomputable def groundOneBody (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (ψ : Config U L N → ℂ)
    (x y : Site L) : ℂ :=
  groundExpect (hop U L N y x) ψ

/-- The condensate fraction `⟨u_0, γ^{(1)} u_0⟩ / N` in a ground vector `ψ` (temperature `0`). -/
noncomputable def groundCondensateFraction (U : ℝ≥0∞) (L N : ℕ) [NeZero L]
    (ψ : Config U L N → ℂ) : ℝ :=
  (∑ x : Site L, ∑ y : Site L, groundOneBody U L N ψ x y).re / ((L : ℝ) ^ 3 * N)

/-- The temperature ceiling `T_*(ρ) = ρ / log (1/ρ)`. -/
noncomputable def tempCeiling (ρ : ℝ) : ℝ := ρ / Real.log (1 / ρ)

/-- The canonical free energy `F_N = -T log Tr e^{-H/T}` at temperature `T > 0`. -/
noncomputable def freeEnergy (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) : ℝ :=
  -T * Real.log (trace (NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • hamiltonian U L N))).re

end BoseHubbard
