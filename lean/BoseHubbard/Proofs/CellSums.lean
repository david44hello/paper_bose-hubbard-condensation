-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Claims
import BoseHubbard.Proofs.Entrywise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the cell-pair estimate over the partition. If no cell has more
than half the volume, at least half the ordered pairs of sites belong
to distinct cells. Entrywise nonnegativity handles the remaining pairs. -/

open Finset
open scoped ENNReal

namespace BoseHubbard.CellSums

variable {V C : Type*} [Fintype V] [Fintype C]

lemma partition_sum (P : C → Finset V) (hP : ∀ x, ∃! a, x ∈ P a) (f : V → ℝ) :
    ∑ x, f x = ∑ a, ∑ x ∈ P a, f x := by
  classical
  have hd : (↑(univ : Finset C) : Set C).PairwiseDisjoint P := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun x hx hy => hab ((hP x).unique hx hy)
  have hu : univ.biUnion P = univ := by
    ext x
    obtain ⟨a, ha, _⟩ := hP x
    exact iff_of_true (mem_biUnion.mpr ⟨a, mem_univ _, ha⟩) (mem_univ _)
  exact (congrArg (fun S => ∑ x ∈ S, f x) hu.symm).trans (sum_biUnion hd)

lemma total_card (P : C → Finset V) (hP : ∀ x, ∃! a, x ∈ P a) :
    (∑ a, ((P a).card : ℝ)) = (Fintype.card V : ℝ) := by
  simpa using (partition_sum P hP (fun _ => 1)).symm

lemma average_all (P : C → Finset V) (hP : ∀ x, ∃! a, x ∈ P a)
    (hsmall : ∀ a, 2 * (P a).card ≤ Fintype.card V) (f : V → V → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ a b, a ≠ b →
      q ≤ (∑ x ∈ P a, ∑ y ∈ P b, f x y) / (((P a).card : ℝ) * (P b).card)) :
    q * (Fintype.card V : ℝ)^2 / 2 ≤ ∑ x, ∑ y, f x y := by
  classical
  let W := (Fintype.card V : ℝ)
  let w := fun a => ((P a).card : ℝ)
  have ws : (∑ a, w a) = W := total_card P hP
  have he (a : C) : W / 2 ≤ ∑ b ∈ univ.erase a, w b := by
    have ha := Finset.sum_erase_add univ w (mem_univ a)
    rw [ws] at ha
    have hle : 2 * w a ≤ W := by dsimp [w, W]; exact_mod_cast hsmall a
    linarith
  have hpair (a b : C) (hne : a ≠ b) :
      q * w a * w b ≤ ∑ x ∈ P a, ∑ y ∈ P b, f x y := by
    have hw : 0 ≤ w a * w b := by dsimp [w]; positivity
    rw [mul_assoc]
    rcases hw.eq_or_lt with heq | hp
    · rw [← heq, mul_zero]
      exact sum_nonneg fun x _ => sum_nonneg fun y _ => hf x y
    exact (le_div_iff₀ hp).mp (h a b hne)
  rw [partition_sum P hP (fun x => ∑ y, f x y)]
  calc
    _ = ∑ a, q * w a * (W / 2) := by
      rw [← sum_mul, ← mul_sum, ws]
      change q * W ^ 2 / 2 = _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ q * w a * (∑ b ∈ univ.erase a, w b) :=
          mul_le_mul_of_nonneg_left (he a) (mul_nonneg hq (Nat.cast_nonneg _))
        _ ≤ ∑ b ∈ univ.erase a, ∑ x ∈ P a, ∑ y ∈ P b, f x y := by
          rw [mul_sum]
          exact Finset.sum_le_sum fun b hb => hpair a b (ne_of_mem_erase hb).symm
        _ ≤ ∑ b, ∑ x ∈ P a, ∑ y ∈ P b, f x y := by
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => sum_nonneg fun x _ => sum_nonneg fun y _ => hf x y
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => (partition_sum P hP (f x)).symm

public theorem condensate_of_grid (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (ρ c T : ℝ)
    (hρ : 0 < ρ) (hc : 0 < c) (hT : 0 < T)
    (hlow : ρ / 2 ≤ (N : ℝ) / (L : ℝ)^3)
    (hhigh : (N : ℝ) / (L : ℝ)^3 ≤ 2 * ρ)
    (P : C → Finset (Site L)) (hP : ∀ x, ∃! a, x ∈ P a)
    (hsmall : ∀ a, 2 * (P a).card ≤ L ^ 3)
    (hpair : ∀ a b, a ≠ b → c * ρ ≤ cellPairAverage U L N T (P a) (P b)) :
    c / 4 ≤ condensateFraction U L N T := by
  have hv : Fintype.card (Site L) = L ^ 3 := by rw [Fintype.card_pi_const, ZMod.card]
  have hA := average_all P hP (fun a => (hsmall a).trans_eq hv.symm)
    (fun x y => (oneBody U L N T x y).re) (oneBody_nonneg U L N T hT) (c * ρ)
    (mul_pos hc hρ).le (by simpa only [cellPairAverage, Complex.re_sum] using hpair)
  rw [hv, Nat.cast_pow] at hA
  have hL : 0 < (L : ℝ)^3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  have hn : 0 < (N : ℝ) := by
    have hm := (le_div_iff₀ hL).mp hlow
    exact (mul_pos (half_pos hρ) hL).trans_le hm
  simp only [condensateFraction, Complex.re_sum]
  rw [le_div_iff₀ (mul_pos hL hn)]
  apply le_trans _ hA
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hhigh) (mul_pos hc hL).le
  linarith

end BoseHubbard.CellSums
