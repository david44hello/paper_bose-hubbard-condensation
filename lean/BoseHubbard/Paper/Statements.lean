-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Routes
public import BoseHubbard.Defs.Spin
public import BoseHubbard.Defs.Claims
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Logic.Relation
public import BoseHubbard.Proofs.Routes
public import BoseHubbard.Proofs.CauchySchwarz
public import BoseHubbard.Proofs.Connectivity
public import BoseHubbard.Proofs.CorollaryC
public import BoseHubbard.Proofs.HardCoreLimit
public import BoseHubbard.Proofs.XYIdentification
public import BoseHubbard.Proofs.TrialBound
public import BoseHubbard.Proofs.CellLimits
public import BoseHubbard.Proofs.CellDeduction

/-!
# The formalized results

Each theorem below is named after the claim of the paper that it formalizes.
-/

@[expose] public section

namespace BoseHubbard

open scoped ENNReal
open MeasureTheory

/-- **Remark 2.1 (planar routes), on `ℤ²`.** Let `μ` be a probability law on routes from `a` to `b`
in `ℤ²` whose steps have sup-norm at most one (this includes nearest-neighbour routes, and the
routes with diagonal steps of the remark's last paragraph), and let `n = ‖a - b‖_∞`. For two
independent routes with law `μ` and `J` their number of common vertices, for every `κ > 0`, every
integer `R ≥ 1` and every integer `0 ≤ k ≤ ⌊n / (2R)⌋`,
`𝔼 exp (κ J) ≥ ((e^κ - 1) H_R / 8)^k`. -/
theorem remark_2_1 (a b : ℤ × ℤ) (μ : PMF (List (ℤ × ℤ)))
    (hμ : ∀ γ ∈ μ.support, IsRouteFor supDist a b γ)
    (κ : ℝ) (hκ : 0 < κ) (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k ≤ supDist a b / (2 * R)) :
    ENNReal.ofReal (((Real.exp κ - 1) * harmonicR R / 8) ^ k) ≤ encounterMoment μ κ :=
  remark_2_1_proof a b μ hμ κ hκ R hR k hk

/-- **Remark 2.1 (planar routes), on the square discrete torus `(ℤ/mℤ)²`.** The same bound for a
probability law on routes from `a` to `b` whose steps have torus sup-distance at most one, with
`n` the torus sup-distance of `a` and `b`. -/
theorem remark_2_1_torus (m : ℕ) [NeZero m] (a b : ZMod m × ZMod m)
    (μ : PMF (List (ZMod m × ZMod m)))
    (hμ : ∀ γ ∈ μ.support, IsRouteFor torusSupDist a b γ)
    (κ : ℝ) (hκ : 0 < κ) (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k ≤ torusSupDist a b / (2 * R)) :
    ENNReal.ofReal (((Real.exp κ - 1) * harmonicR R / 8) ^ k) ≤ encounterMoment μ κ :=
  remark_2_1_torus_proof m a b μ hμ κ hκ R hR k hk

/-- **Remark 2.1, exponential growth, on `ℤ²`.** For every `κ > 0` there is an integer `R ≥ 1`
(one with `(e^κ - 1) H_R ≥ 16`) such that `𝔼 exp (κ J) ≥ 2^⌊n / (2R)⌋` for every law on routes as in
`remark_2_1`; so `𝔼 exp (κ J)` grows exponentially in `n = ‖a - b‖_∞`. -/
theorem remark_2_1_exponential (κ : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (a b : ℤ × ℤ) (μ : PMF (List (ℤ × ℤ))),
      (∀ γ ∈ μ.support, IsRouteFor supDist a b γ) →
        (2 : ℝ≥0∞) ^ (supDist a b / (2 * R)) ≤ encounterMoment μ κ :=
  remark_2_1_exponential_proof κ hκ

/-- **Remark 2.1, exponential growth, on square discrete tori.** The same, with one `R` for all
side lengths `m`. -/
theorem remark_2_1_exponential_torus (κ : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (m : ℕ) [NeZero m] (a b : ZMod m × ZMod m)
      (μ : PMF (List (ZMod m × ZMod m))),
      (∀ γ ∈ μ.support, IsRouteFor torusSupDist a b γ) →
        (2 : ℝ≥0∞) ^ (torusSupDist a b / (2 * R)) ≤ encounterMoment μ κ :=
  remark_2_1_exponential_torus_proof κ hκ

/-- **Corollary C, the identification.** Let `U = ∞` and `L ≥ 3`. The map sending a spin
configuration with `N` up spins to its set of up sites identifies the sector `∑_x S_x^z = N - L³/2`
with the hard-core `N`-particle basis, so that `n_x ↔ S_x^z + 1/2`, `a_x^† a_y ↔ S_x^+ S_y^-`, and
`H^∞_{N,L} = -2 ∑_{{x,y} bond} (S_x^x S_y^x + S_x^y S_y^y) + 6N` on the sector. -/
theorem corollary_C_identification (L N : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ e : Sector L N ≃ Config ⊤ L N,
      (∀ (σ : Sector L N) (x : Site L), occ (e σ) x = if σ.1 x then 1 else 0) ∧
      (∀ (x y : Site L) (σ' σ : Sector L N),
        compress N (sPlus x * sMinus y) σ' σ = hop ⊤ L N x y (e σ') (e σ)) ∧
      (∀ (x : Site L) (σ' σ : Sector L N),
        compress N (sZ x) σ' σ + (if σ' = σ then (1 / 2 : ℂ) else 0) = hop ⊤ L N x x (e σ') (e σ)) ∧
      (∀ σ' σ : Sector L N,
        compress N (xyHamiltonian L) σ' σ + (if σ' = σ then (6 * N : ℂ) else 0) =
          hamiltonian ⊤ L N (e σ') (e σ)) :=
  corollary_C_identification_proof L N hL

/-- **Corollary C (XY model at fixed magnetization), deduced from Theorem A.** There are
`ρ_* > 0`, `c_* > 0` and volumes `L₀(·)` such that for every finite-volume magnetization with
`0 < N/L³ = σ + 1/2 < ρ_*`, every `L ≥ L₀(σ + 1/2)` and every `0 ≤ T ≤ T_*(σ + 1/2)`,
`L^{-6} ∑_{x,y} ⟨S_x^+ S_y^-⟩_{σ,L,T} ≥ c_* (σ + 1/2)` (at `T = 0` in every ground vector of the
sector). -/
theorem corollary_C_of_theorem_A (hA : TheoremAClaim) :
    ∃ ρstar : ℝ, 0 < ρstar ∧ ∃ cstar : ℝ, 0 < cstar ∧ ∃ L₀ : ℝ → ℕ,
      ∀ (L : ℕ) [NeZero L] (N : ℕ), 0 < (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 < ρstar →
        L₀ ((N : ℝ) / (L : ℝ) ^ 3) ≤ L →
        (∀ T : ℝ, 0 < T → T ≤ tempCeiling ((N : ℝ) / (L : ℝ) ^ 3) →
          cstar * ((N : ℝ) / (L : ℝ) ^ 3) ≤ xyCorrelation L N T) ∧
        (∀ ψ : Sector L N → ℂ, IsGroundVector (compress N (xyHamiltonian L)) ψ →
          cstar * ((N : ℝ) / (L : ℝ) ^ 3) ≤ xyGroundCorrelation L N ψ) :=
  corollary_C_of_theorem_A_proof (fun L N _ hL => corollary_C_identification L N hL) hA

/-- **Theorem A, hard core and zero temperature (Section 6).** The bound of Theorem A for finite
`U ∈ [U₀, ∞)` and positive temperature `0 < T ≤ T_*(ρ)` implies the full Theorem A: it passes to
the hard core `U = ∞` (limit `U → ∞` at fixed `N`, `L`, `T`) and to temperature `0` (every ground
vector; the ground state is unique on the connected configuration graph). -/
theorem theorem_A_hard_core_and_zero_temperature (hfin : TheoremAFiniteClaim) : TheoremAClaim :=
  theorem_A_hard_core_and_zero_temperature_proof hfin

/-- **Theorem A′, hard core and zero temperature (Section 7, last sentence of the proof).** The
bound of Theorem A′ for finite `U ∈ [U₀, ∞)` and positive temperature implies the full Theorem A′,
at `U = ∞` and in every ground vector at `T = 0`. -/
theorem theorem_A_prime_hard_core_and_zero_temperature (hfin : TheoremAPrimeFiniteClaim) :
    TheoremAPrimeClaim :=
  theorem_A_prime_hard_core_and_zero_temperature_proof hfin

/-- **From the cell-pair bound to the condensate fraction (not printed in the paper).** The bound
of Theorem A′ for finite `U` and positive temperature implies the bound of Theorem A in the same
range: summing over pairs of distinct cells, the pairs within one cell contribute a nonnegative
amount and the largest cell has at most half the sites on large grids. -/
theorem theorem_A_finite_of_theorem_A_prime_finite (h : TheoremAPrimeFiniteClaim) :
    TheoremAFiniteClaim :=
  theorem_A_finite_of_theorem_A_prime_finite_proof h

/-- **Hard-core connectivity (proof of Theorem A, hard core and zero temperature).** For
`U = ∞` and `N < L³`, any two hard-core configurations are joined by a chain of single
nearest-neighbour hops onto empty sites (each step has a nonzero hopping matrix element). -/
theorem hard_core_configurations_connected (L : ℕ) [NeZero L] (N : ℕ) (hN : N < L ^ 3)
    (s t : Config ⊤ L N) :
    Relation.ReflTransGen (fun u v : Config ⊤ L N => ∃ x : Site L, ∃ y ∈ nbrs x, hop ⊤ L N x y u v ≠ 0)
      s t :=
  hard_core_configurations_connected_proof L N hN s t

/-- **Trial-state bound (proof of Corollary 8.1).** For `U ∈ (0, ∞]`, `L ≥ 3`, `V = L³`, every
`j ≤ V` and every `T > 0`, the canonical free energy satisfies `F_j ≤ 6 j (j - 1) / (V - 1)`. -/
theorem trial_free_energy_bound (U : ℝ≥0∞) (hU : 0 < U) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (j : ℕ)
    (hj : j ≤ L ^ 3) (T : ℝ) (hT : 0 < T) :
    freeEnergy U L j T ≤ 6 * (j : ℝ) * ((j : ℝ) - 1) / ((L : ℝ) ^ 3 - 1) :=
  trial_free_energy_bound_proof U hU L hL j hj T hT

/-- **The last step of the proof of Theorem A.** If `ν ≪ μ`, `ν` has mass at least `υ/2` and
`∫ (dν/dμ)² dμ ≤ C`, then by Cauchy–Schwarz the mass of `μ` is at least `υ² / (4C)`. -/
theorem theorem_A_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.SigmaFinite ν] (hνμ : ν ≪ μ) (υ C : ℝ≥0∞)
    (hmass : υ / 2 ≤ ν Set.univ) (hsq : ∫⁻ ω, (ν.rnDeriv μ ω) ^ 2 ∂μ ≤ C) :
    υ ^ 2 / (4 * C) ≤ μ Set.univ :=
  theorem_A_cauchy_schwarz_proof μ ν hνμ υ C hmass hsq

end BoseHubbard
