-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
public import BoseHubbard.Defs.Grid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Geometry of the rounded grid

The half-open cells partition the torus even when successive boundaries coincide.
For at least four subdivisions per axis and side length at least four, each cell
fits in a cube of side `L / 2`, with division in the natural numbers.
-/

namespace BoseHubbard

namespace GridGeometry

private theorem boundary_mono (L n : ℕ) : Monotone (gridBoundary L n) := by
  intro i j hij
  unfold gridBoundary
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))

private theorem coordinate_cover {L n : ℕ} (hn : 1 ≤ n) {v : ℕ} (hv : v < L) :
    ∃ i : Fin n, gridBoundary L n i ≤ v ∧ v < gridBoundary L n ((i : ℕ) + 1) := by
  have hend : v < gridBoundary L n n := by
    unfold gridBoundary
    rwa [mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
  have hzero : ¬ v < gridBoundary L n 0 := by simp [gridBoundary]
  obtain ⟨i, hlo, hhi⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j => v < gridBoundary L n j) hzero ⟨n, hend⟩
  have hle : gridBoundary L n i ≤ v := le_of_not_gt hlo
  have hi : i < n := (boundary_mono L n).reflect_lt (hle.trans_lt hend)
  exact ⟨⟨i, hi⟩, hle, hhi⟩

private theorem boundary_step {L n : ℕ} (hL : 4 ≤ L) (hn : 4 ≤ n) (i : ℕ) :
    gridBoundary L n (i + 1) ≤ gridBoundary L n i + L / 2 := by
  have hside : (L : ℝ) / n ≤ ↑(L / 2 : ℕ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).2
    have h : L ≤ L / 2 * n := calc
      L ≤ L / 2 * 4 := by omega
      _ ≤ L / 2 * n := Nat.mul_le_mul_left _ hn
    exact_mod_cast h
  unfold gridBoundary
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Nat.floor_add_natCast (by positivity)]
  exact Nat.floor_mono (add_le_add_right hside _)

end GridGeometry

open GridGeometry

/-- Each site belongs to exactly one cell of the rounded grid. -/
public theorem grid_cover (L n : ℕ) [NeZero L] (hn : 1 ≤ n) (x : Site L) :
    ∃! c : Fin 3 → Fin n, x ∈ gridCell L n c := by
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun k => coordinate_cover hn (ZMod.val_lt (x k))
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, ?_⟩
  intro d hd
  funext k
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hd).2 k
  have hmono := boundary_mono L n
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ (hmono.reflect_lt (hlo.trans_lt (hc k).2))
  · exact Nat.le_of_lt_succ (hmono.reflect_lt ((hc k).1.trans_lt hhi))

/-- Each cell contains at most half the sites of the torus. -/
public theorem grid_small (L n : ℕ) [NeZero L] (hL : 4 ≤ L) (hn : 4 ≤ n) (c : Fin 3 → Fin n) :
    2 * (gridCell L n c).card ≤ L ^ 3 := by
  let offset (x : ↥(gridCell L n c)) (k : Fin 3) : Fin (L / 2) :=
    ⟨(x.val k).val - gridBoundary L n (c k), by
      obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp x.property).2 k
      have hstep := boundary_step hL hn (c k)
      omega⟩
  have hinj : Function.Injective offset := by
    intro x y h
    apply Subtype.ext
    funext k
    apply ZMod.val_injective L
    have hx := ((Finset.mem_filter.mp x.property).2 k).1
    have hy := ((Finset.mem_filter.mp y.property).2 k).1
    have heq := congrArg Fin.val (congrFun h k)
    simp only [offset] at heq
    omega
  have hcard : (gridCell L n c).card ≤ (L / 2) ^ 3 := by
    simpa only [Fintype.card_coe, Fintype.card_pi_const, Fintype.card_fin] using
      Fintype.card_le_of_injective offset hinj
  refine (Nat.mul_le_mul_left 2 hcard).trans ?_
  rw [pow_succ' (L / 2), ← mul_assoc, pow_succ' L]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

end BoseHubbard
