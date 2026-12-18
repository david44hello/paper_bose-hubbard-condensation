-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import Mathlib.Tactic.FinCases

/-! Transfer a particle between arbitrary sites without disturbing the other
occupations at the end of the transfer. At an occupied intermediate site,
first transfer its particle onwards. At a vacant one, first fill it. -/

namespace BoseHubbard
namespace Connectivity
open Finset
open scoped ENNReal

variable {L N : ℕ} [NeZero L]

abbrev HC (L N : ℕ) := Config ⊤ L N

def filled (s : HC L N) : Finset (Site L) := ⟨s.1, s.property rfl⟩

omit [NeZero L] in
lemma filled_inj : Function.Injective (filled (L := L) (N := N)) :=
  fun _ _ h => Subtype.ext (Sym.coe_injective (congrArg Finset.val h))

omit [NeZero L] in
lemma filled_card (s : HC L N) : (filled s).card = N := Sym.card_coe

def move (S : Finset (Site L)) (x y : Site L) := insert y (S.erase x)

omit [NeZero L] in
lemma make_move (s : HC L N) (x y : Site L) (hx : x ∈ filled s) (hy : y ∉ filled s) :
    ∃ t : HC L N, filled t = move (filled s) x y := by
  let S := move (filled s) x y
  have hS : S.card = N := by
    have h : y ∉ (filled s).erase x := fun h => hy (mem_of_mem_erase h)
    rw [show S = insert y ((filled s).erase x) from rfl, card_insert_of_notMem h,
      card_erase_add_one hx, filled_card]
  exact ⟨⟨Sym.mk S.val hS, fun _ => S.nodup⟩, rfl⟩

def reaches (s t : HC L N) : Prop :=
  Relation.ReflTransGen (fun u v : Config ⊤ L N => ∃ x : Site L, ∃ y ∈ nbrs x,
    hop ⊤ L N x y u v ≠ 0) s t

def transfer (N : ℕ) (x y : Site L) : Prop :=
  ∀ s t : HC L N, x ∈ filled s → y ∉ filled s → filled t = move (filled s) x y → reaches s t

lemma neighbour_transfer (N : ℕ) (x y : Site L) (hn : y ∈ nbrs x) : transfer N x y := by
  intro s t hx hy ht
  have hxy : x ≠ y := by intro h; exact hy (h ▸ hx)
  have hye : y ∉ (filled s).erase x := fun h => hy (mem_of_mem_erase h)
  have hyt : y ∈ filled t := by rw [ht]; exact mem_insert_self _ _
  have hs : (s.val : Multiset (Site L)) = x ::ₘ ((filled s).erase x).val := by
    rw [← insert_val_of_notMem (notMem_erase x (filled s)), insert_erase hx]
    rfl
  have hv : (t.val : Multiset (Site L)) = y ::ₘ ((filled s).erase x).val :=
    (congrArg Finset.val ht).trans (insert_val_of_notMem hye)
  have he : (s.val : Multiset (Site L)) + {y} = (t.val : Multiset (Site L)) + {x} := by
    rw [add_comm, Multiset.singleton_add, add_comm, Multiset.singleton_add, hs, hv,
      Multiset.cons_swap]
  have hxs : occ s x = 1 := Multiset.count_eq_one_of_mem (s.property rfl) hx
  have hyt' : occ t y = 1 := Multiset.count_eq_one_of_mem (t.property rfl) hyt
  exact Relation.ReflTransGen.single ⟨x, y, hn, by simp [hop, hxy, he, hxs, hyt']⟩

lemma transfer_refl (N : ℕ) (x : Site L) : transfer N x x :=
  fun _ _ hx hx' => (hx' hx).elim

lemma transfer_trans (x y z : Site L) (hxy : transfer N x y) (hyz : transfer N y z) :
    transfer N x z := by
  intro s t hx hz ht
  by_cases hy : y ∈ filled s
  · obtain ⟨u, hu⟩ := make_move s y z hy hz
    have hyz' : y ≠ z := by intro e; exact hz (e ▸ hy)
    by_cases he : x = y
    · subst y
      exact hyz s t hx hz ht
    have hxu : x ∈ filled u := by rw [hu]; simp [move, hx, he]
    have hyu : y ∉ filled u := by rw [hu]; simp [move, hyz']
    refine Relation.ReflTransGen.trans (hyz s u hy hz hu) (hxy u t hxu hyu ?_)
    rw [ht, hu]
    ext v
    simp only [move, mem_insert, mem_erase]
    grind
  · obtain ⟨u, hu⟩ := make_move s x y hx hy
    by_cases he : y = z
    · subst z
      exact hxy s t hx hy ht
    have hyu : y ∈ filled u := by rw [hu]; exact mem_insert_self _ _
    have hzu : z ∉ filled u := by rw [hu]; simp [move, Ne.symm he, hz]
    refine Relation.ReflTransGen.trans (hxy s u hx hy hu) (hyz u t hyu hzu ?_)
    rw [ht, hu]
    ext v
    simp only [move, mem_insert, mem_erase]
    grind

lemma add_one_transfer (N : ℕ) (x : Site L) (i : Fin 3) : transfer N x (shift x i 1) := by
  by_cases h : shift x i 1 = x
  · rw [h]
    exact transfer_refl _ _
  apply neighbour_transfer
  exact mem_erase.mpr ⟨h, mem_image.mpr ⟨(i, true), mem_univ _, rfl⟩⟩

lemma add_nat_transfer (N : ℕ) (x : Site L) (i : Fin 3) (n : ℕ) :
    transfer N x (shift x i n) := by
  induction n with
  | zero => simpa [shift] using transfer_refl N x
  | succ n ih =>
    have he : shift x i n.succ = shift (shift x i n) i 1 := by
      ext j
      by_cases hj : j = i <;> simp [shift, hj, add_assoc]
    rw [he]
    exact transfer_trans _ _ _ ih (add_one_transfer _ _ _)

lemma coordinate_transfer (N : ℕ) (x : Site L) (i : Fin 3) (v : ZMod L) :
    transfer N x (Function.update x i v) := by
  have h := add_nat_transfer N x i (v - x i).val
  simpa only [ZMod.natCast_zmod_val, shift, add_sub_cancel] using h

lemma any_transfer (N : ℕ) (x y : Site L) : transfer N x y := by
  let a := Function.update x 0 (y 0)
  let b := Function.update a 1 (y 1)
  have h : Function.update b 2 (y 2) = y := by
    ext i
    fin_cases i <;> simp [b, a, Function.update]
  exact transfer_trans x a y (coordinate_transfer _ _ _ _) (transfer_trans a b y
    (coordinate_transfer _ _ _ _) (h ▸ coordinate_transfer N b 2 (y 2)))

lemma by_difference (s t : HC L N) (n : ℕ) (hn : (filled s \ filled t).card ≤ n) :
    reaches s t := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases heq : filled s = filled t
    · rw [filled_inj heq]
      exact Relation.ReflTransGen.refl
    have hst : ¬filled s ⊆ filled t :=
      fun h => heq (eq_of_subset_of_card_le h (by simp only [filled_card, le_refl]))
    have hts : ¬filled t ⊆ filled s :=
      fun h => heq (eq_of_subset_of_card_le h (by simp only [filled_card, le_refl])).symm
    obtain ⟨x, hx, hxt⟩ := not_subset.mp hst
    obtain ⟨y, hy, hys⟩ := not_subset.mp hts
    obtain ⟨u, hu⟩ := make_move s x y hx hys
    have hlt : filled u \ filled t ⊂ filled s \ filled t := by
      rw [hu]
      constructor
      · intro z hz
        simp only [mem_sdiff, move, mem_insert, mem_erase] at hz ⊢
        grind
      · intro h
        have hx' := h (mem_sdiff.mpr ⟨hx, hxt⟩)
        simp only [mem_sdiff, move, mem_insert, mem_erase] at hx'
        grind
    exact Relation.ReflTransGen.trans (any_transfer N x y s u hx hys hu)
      (ih _ ((card_lt_card hlt).trans_le hn) u le_rfl)

end Connectivity

open Connectivity
open scoped ENNReal

public theorem hard_core_configurations_connected_proof (L : ℕ) [NeZero L] (N : ℕ) (hN : N < L ^ 3)
    (s t : Config ⊤ L N) :
    Relation.ReflTransGen (fun u v : Config ⊤ L N => ∃ x : Site L, ∃ y ∈ nbrs x, hop ⊤ L N x y u v ≠ 0)
      s t := by
  apply by_difference s t (L ^ 3)
  exact (Finset.card_le_card Finset.sdiff_subset).trans ((filled_card s).le.trans hN.le)

end BoseHubbard
