-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard

/-!
# The spin-½ XY model on the discrete torus

The space `⨂_{x ∈ Λ_L} ℂ²` has the basis of spin configurations `σ : Λ_L → Bool` (`true` = up).

* `sPlus x`, `sMinus x`, `sZ x` are `S_x^+`, `S_x^-`, `S_x^z`; `sX x = (S_x^+ + S_x^-)/2` and
  `sY x = (S_x^+ - S_x^-)/(2i)`.
* `xyHamiltonian L` is `-2 ∑_{{x,y} bond} (S_x^x S_y^x + S_x^y S_y^y)`, written as the sum over
  directed bonds `-∑_x ∑_{y ∈ nbrs x} (S_x^x S_y^x + S_x^y S_y^y)`.
* `Sector L N` is the set of spin configurations with `N` up spins, i.e. `∑_x S_x^z = N - L³/2`;
  `compress A` is the block of an operator on this sector.
* `xyCorrelation L N T` is `L^{-6} ∑_{x,y} ⟨S_x^+ S_y^-⟩` in the Gibbs state of the XY Hamiltonian on
  the sector at temperature `T > 0`, and `xyGroundCorrelation` the same in a ground vector of that
  block (temperature `0`); real parts are taken (the quantities are real).
-/

@[expose] public section

namespace BoseHubbard

open Matrix
open scoped ENNReal

/-- Spin configurations on `Λ_L` (`true` = up). -/
abbrev Spin (L : ℕ) := Site L → Bool

variable {L : ℕ} [NeZero L]

/-- The raising operator `S_x^+`. -/
def sPlus (x : Site L) : Matrix (Spin L) (Spin L) ℂ :=
  fun σ' σ => if σ x = false ∧ σ' = Function.update σ x true then 1 else 0

/-- The lowering operator `S_x^-`. -/
def sMinus (x : Site L) : Matrix (Spin L) (Spin L) ℂ :=
  fun σ' σ => if σ x = true ∧ σ' = Function.update σ x false then 1 else 0

/-- The operator `S_x^z`. -/
noncomputable def sZ (x : Site L) : Matrix (Spin L) (Spin L) ℂ :=
  diagonal fun σ => if σ x then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

/-- The operator `S_x^x = (S_x^+ + S_x^-)/2`. -/
noncomputable def sX (x : Site L) : Matrix (Spin L) (Spin L) ℂ := (1 / 2 : ℂ) • (sPlus x + sMinus x)

/-- The operator `S_x^y = (S_x^+ - S_x^-)/(2i)`. -/
noncomputable def sY (x : Site L) : Matrix (Spin L) (Spin L) ℂ :=
  (1 / (2 * Complex.I)) • (sPlus x - sMinus x)

/-- The XY Hamiltonian `-2 ∑_{{x,y} bond} (S_x^x S_y^x + S_x^y S_y^y)`. -/
noncomputable def xyHamiltonian (L : ℕ) [NeZero L] : Matrix (Spin L) (Spin L) ℂ :=
  ∑ x : Site L, ∑ y ∈ nbrs x, -(sX x * sX y + sY x * sY y)

/-- The sector `∑_x S_x^z = N - L³/2`: spin configurations with exactly `N` up spins. -/
abbrev Sector (L : ℕ) [NeZero L] (N : ℕ) : Type :=
  {σ : Spin L // (Finset.univ.filter fun x => σ x = true).card = N}

/-- The block of an operator on the sector with `N` up spins. -/
def compress (N : ℕ) (A : Matrix (Spin L) (Spin L) ℂ) : Matrix (Sector L N) (Sector L N) ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- `L^{-6} ∑_{x,y} ⟨S_x^+ S_y^-⟩` in the Gibbs state of the XY Hamiltonian on the sector with
`N` up spins, at temperature `T > 0`. -/
noncomputable def xyCorrelation (L : ℕ) [NeZero L] (N : ℕ) (T : ℝ) : ℝ :=
  (∑ x : Site L, ∑ y : Site L,
    gibbsExpect (compress N (xyHamiltonian L)) (compress N (sPlus x * sMinus y)) T).re / (L : ℝ) ^ 6

/-- `L^{-6} ∑_{x,y} ⟨ψ, S_x^+ S_y^- ψ⟩ / ⟨ψ, ψ⟩` for a vector `ψ` on the sector with `N` up spins. -/
noncomputable def xyGroundCorrelation (L : ℕ) [NeZero L] (N : ℕ) (ψ : Sector L N → ℂ) : ℝ :=
  (∑ x : Site L, ∑ y : Site L, groundExpect (compress N (sPlus x * sMinus y)) ψ).re / (L : ℝ) ^ 6

end BoseHubbard
