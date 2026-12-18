-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Claims
import BoseHubbard.Proofs.GridGeometry
import BoseHubbard.Proofs.CellSums
import Mathlib.Tactic.Positivity

/-! A uniform lower bound across distinct cells yields a positive
condensate fraction. Increase only the volume threshold so that there
are at least four subdivisions along each axis. -/

namespace BoseHubbard

public theorem theorem_A_finite_of_theorem_A_prime_finite_proof
    (h : TheoremAPrimeFiniteClaim) : TheoremAFiniteClaim := by
  intro U₀ hU₀
  obtain ⟨K, hK, c, hc, ρstar, hρstar, hb⟩ := h U₀ hU₀
  refine ⟨ρstar, hρstar, c / 4, by positivity, ?_⟩
  intro ρ hρ hρ'
  obtain ⟨L₀, hL₀⟩ := hb ρ hρ hρ'
  refine ⟨max L₀ (max 4 ⌈4*K / Real.sqrt ρ⌉₊), ?_⟩
  intro U hU L _ hL N hlow hhigh T hT hT'
  obtain ⟨hbig, hL'⟩ := max_le_iff.mp hL
  obtain ⟨hfour, hsize⟩ := max_le_iff.mp hL'
  have hn : 4 ≤ gridCount L ρ K := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ hK]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hρ)).mp (Nat.ceil_le.mp hsize)
  exact CellSums.condensate_of_grid _ _ _ ρ c T hρ hc hT hlow hhigh
    (gridCell L (gridCount L ρ K)) (grid_cover L _ (by omega)) (grid_small L _ hfour hn)
    (fun a b hab => hL₀ U hU L hbig N hlow hhigh a b hab T hT hT')

end BoseHubbard
