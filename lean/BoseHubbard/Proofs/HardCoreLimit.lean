-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Claims
import BoseHubbard.Proofs.GroundCooling
import BoseHubbard.Proofs.GroundSimplicity
import BoseHubbard.Proofs.HardCoreModel
import BoseHubbard.Proofs.HoppingGraph
import BoseHubbard.Proofs.PenaltyLimit
import Mathlib.Tactic.Linarith

/-! At fixed volume, take the hard-core limit at positive temperature,
then the zero-temperature limit at any repulsion. Both passages use the
same lower bound on the condensate fraction. -/

open Filter Topology
open scoped ENNReal

namespace BoseHubbard

/-- The Gibbs expectation of each one-particle matrix entry converges
to that of the compressed hard-core operators. -/
public theorem oneBody_hard_limit (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (T : ℝ) (hT : 0 < T) (x y : Site L) :
    Tendsto (fun u : ℝ => oneBody (ENNReal.ofReal u) L N T x y) atTop
      (𝓝 (oneBody ⊤ L N T x y)) := by
  let : Nonempty (Config ⊤ L N) := hard_config_nonempty L N hN
  let : Nonempty (Config 0 L N) := Nonempty.map (hardInc L N) inferInstance
  have h := Penalty.gibbs_limit (hardInc L N) (hamiltonian 0 L N)
    (hamiltonian_hermitian 0 L N) (collision L N) (collision_nonneg L N)
    (collision_zero L N) T hT (hop 0 L N y x)
  rw [hard_ham, hard_hop] at h
  exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu =>
    (soft_expect L N x y T u hu).symm)

/-- Connectivity and the sign of the hopping terms give a unique ground
state up to scalar multiplication. Thus cooling gives the expectation in
any specified ground vector. -/
public theorem oneBody_ground_limit (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (ψ : Config U L N → ℂ) (hψ : IsGroundVector (hamiltonian U L N) ψ)
    (x y : Site L) :
    Tendsto (fun T => oneBody U L N T x y) (𝓝[>] 0) (𝓝 (groundOneBody U L N ψ x y)) := by
  have hh := hamiltonian_hermitian U L N
  exact cooling_limit _ hh ψ hψ
    (ground_unique _ hh (hamiltonian_offdiag U L N) (hamiltonian_connected U L N hN) ψ hψ)
    (hop U L N y x)

public theorem condensate_hard_limit (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (T : ℝ) (hT : 0 < T) :
    Tendsto (fun u : ℝ => condensateFraction (ENNReal.ofReal u) L N T) atTop
      (𝓝 (condensateFraction ⊤ L N T)) := by
  have ht := tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ
    fun y _ => oneBody_hard_limit L N hN T hT x y
  exact ((Complex.continuous_re.tendsto _).comp ht).div_const _

public theorem condensate_ground_limit (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (ψ : Config U L N → ℂ) (hψ : IsGroundVector (hamiltonian U L N) ψ) :
    Tendsto (fun T => condensateFraction U L N T) (𝓝[>] 0)
      (𝓝 (groundCondensateFraction U L N ψ)) := by
  have ht := tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ
    fun y _ => oneBody_ground_limit U L N hN ψ hψ x y
  exact ((Complex.continuous_re.tendsto _).comp ht).div_const _

/-- Uniformity in finite repulsion and positive temperature gives the
hard-core and ground-state conclusions with the same constant. -/
public theorem theorem_A_hard_core_and_zero_temperature_proof
    (hfin : TheoremAFiniteClaim) : TheoremAClaim := by
  intro U₀ hU₀
  obtain ⟨ρstar, hρstar, cstar, hcstar, hb⟩ := hfin U₀ hU₀
  refine ⟨min ρstar (1 / 4), lt_min hρstar (by norm_num), cstar, hcstar, ?_⟩
  intro ρ hρ hρ'
  obtain ⟨hsmall, hquarter⟩ := lt_min_iff.mp hρ'
  obtain ⟨L₀, hL₀⟩ := hb ρ hρ hsmall
  refine ⟨L₀, ?_⟩
  intro U hU L _ hL N hlow hhigh
  have hN : N < L ^ 3 := by
    have hlt : (N : ℝ) / (L : ℝ)^3 < 1 := by linarith
    have hcast := (div_lt_one (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3 : 0 < (L : ℝ)^3)).mp hlt
    exact_mod_cast hcast
  have hpos (T : ℝ) (hT : 0 < T) (hT' : T ≤ tempCeiling ρ) :
      cstar ≤ condensateFraction U L N T := by
    by_cases hu : U = ⊤
    · subst U
      apply ge_of_tendsto (condensate_hard_limit L N hN T hT)
      filter_upwards [eventually_ge_atTop U₀] with u hu'
      exact hL₀ u hu' L hL N hlow hhigh T hT hT'
    · have hu' : U₀ ≤ U.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hu).mp hU
      simpa only [ENNReal.ofReal_toReal hu] using
        hL₀ U.toReal hu' L hL N hlow hhigh T hT hT'
  refine ⟨hpos, ?_⟩
  intro ψ hψ
  have ht : 0 < tempCeiling ρ :=
    div_pos hρ (Real.log_pos ((one_lt_div hρ).mpr (by linarith)))
  apply ge_of_tendsto (condensate_ground_limit U L N hN ψ hψ)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with T hT hT'
  exact hpos T hT (le_of_lt hT')

end BoseHubbard
