-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Claims
import BoseHubbard.Proofs.HardCoreLimit
import Mathlib.Tactic.Linarith

/-! Pass both finite-volume limits through the finite cell sums.
The cells depend on the volume and density alone. -/

open Filter Topology
open scoped ENNReal

namespace BoseHubbard

public theorem cell_hard_limit (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (T : ℝ) (hT : 0 < T) (A B : Finset (Site L)) :
    Tendsto (fun u : ℝ => cellPairAverage (ENNReal.ofReal u) L N T A B) atTop
      (𝓝 (cellPairAverage ⊤ L N T A B)) := by
  have ht := tendsto_finsetSum A fun x _ => tendsto_finsetSum B
    fun y _ => oneBody_hard_limit L N hN T hT x y
  exact ((Complex.continuous_re.tendsto _).comp ht).div_const _

public theorem cell_ground_limit (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (hN : N < L ^ 3)
    (ψ : Config U L N → ℂ) (hψ : IsGroundVector (hamiltonian U L N) ψ) (A B : Finset (Site L)) :
    Tendsto (fun T => cellPairAverage U L N T A B) (𝓝[>] 0)
      (𝓝 (groundCellPairAverage U L N ψ A B)) := by
  have ht := tendsto_finsetSum A fun x _ => tendsto_finsetSum B
    fun y _ => oneBody_ground_limit U L N hN ψ hψ x y
  exact ((Complex.continuous_re.tendsto _).comp ht).div_const _

public theorem theorem_A_prime_hard_core_and_zero_temperature_proof
    (hfin : TheoremAPrimeFiniteClaim) : TheoremAPrimeClaim := by
  intro U₀ hU₀
  obtain ⟨K, hK, c, hc, ρstar, hρstar, hb⟩ := hfin U₀ hU₀
  refine ⟨K, hK, c, hc, min ρstar (1 / 4), lt_min hρstar (by norm_num), ?_⟩
  intro ρ hρ hρ'
  obtain ⟨hsmall, hquarter⟩ := lt_min_iff.mp hρ'
  obtain ⟨L₀, hL₀⟩ := hb ρ hρ hsmall
  refine ⟨L₀, ?_⟩
  intro U hU L _ hL N hlow hhigh i j hij
  let A := gridCell L (gridCount L ρ K) i
  let B := gridCell L (gridCount L ρ K) j
  have hN : N < L ^ 3 := by
    have hlt : (N : ℝ) / (L : ℝ)^3 < 1 := by linarith
    have hcast := (div_lt_one (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3 : 0 < (L : ℝ)^3)).mp hlt
    exact_mod_cast hcast
  have hpos (T : ℝ) (hT : 0 < T) (hT' : T ≤ tempCeiling ρ) :
      c * ρ ≤ cellPairAverage U L N T A B := by
    by_cases hu : U = ⊤
    · subst U
      apply ge_of_tendsto (cell_hard_limit L N hN T hT A B)
      filter_upwards [eventually_ge_atTop U₀] with u hu'
      exact hL₀ u hu' L hL N hlow hhigh i j hij T hT hT'
    · have hu' : U₀ ≤ U.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hu).mp hU
      simpa only [ENNReal.ofReal_toReal hu] using
        hL₀ U.toReal hu' L hL N hlow hhigh i j hij T hT hT'
  refine ⟨hpos, ?_⟩
  intro ψ hψ
  have ht : 0 < tempCeiling ρ :=
    div_pos hρ (Real.log_pos ((one_lt_div hρ).mpr (by linarith)))
  apply ge_of_tendsto (cell_ground_limit U L N hN ψ hψ A B)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with T hT hT'
  exact hpos T hT (le_of_lt hT')

end BoseHubbard
