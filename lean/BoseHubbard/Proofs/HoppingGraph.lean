-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import BoseHubbard.Proofs.Connectivity
import Mathlib.Tactic.FinCases

/-!
# The hopping graph of the Bose–Hubbard Hamiltonian

Reversing a bond takes the adjoint of its hopping matrix. Off the diagonal,
the Hamiltonian is the negative sum of the hopping matrices, whose entries
are real and nonnegative. Thus any nonzero hop gives a strictly negative entry.

For finite repulsion we lift paths on the torus to paths of multisets, moving
one particle at a time. For hard-core configurations we use the paths that
preserve the occupation constraint.
-/

namespace BoseHubbard

open Matrix
open scoped ENNReal

namespace HoppingGraph

variable {U : ℝ≥0∞} {L N : ℕ} [NeZero L]

lemma reverse_nbr {x y : Site L} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
  refine Finset.mem_erase.mpr ⟨hne.symm, ?_⟩
  obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image.mpr ⟨(i, !b), Finset.mem_univ _, ?_⟩
  funext j
  by_cases hj : j = i <;> cases b <;> simp [shift, hj]

lemma hop_conjTranspose (U : ℝ≥0∞) (N : ℕ) (x y : Site L) :
    (hop U L N x y)ᴴ = hop U L N y x := by
  ext i j
  by_cases hxy : x = y
  · subst y
    by_cases hij : i = j
    · subst j
      simp [hop]
    · simp [hop, hij, Ne.symm hij]
  · simp [hop, hxy, eq_comm, mul_comm]
    split <;> simp

lemma sum_hop_swap (U : ℝ≥0∞) (L N : ℕ) [NeZero L] :
    (∑ x : Site L, ∑ y ∈ nbrs x, hop U L N y x) =
      ∑ x : Site L, ∑ y ∈ nbrs x, hop U L N x y := by
  apply Finset.sum_comm' (f := fun x y => hop U L N y x)
  intro x y
  simp only [Finset.mem_univ, true_and, and_true]
  exact ⟨reverse_nbr, reverse_nbr⟩

lemma hop_diagonal (U : ℝ≥0∞) (N : ℕ) (x : Site L) :
    hop U L N x x = diagonal (fun i : Config U L N => (occ i x : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [hop, h]

lemma interaction_offdiag {i j : Config U L N} (hij : i ≠ j) (x : Site L) :
    (hop U L N x x * (hop U L N x x - 1)) i j = 0 := by
  rw [hop_diagonal, diagonal_mul, Matrix.sub_apply, diagonal_apply_ne _ hij, one_apply_ne hij,
    sub_zero, mul_zero]

lemma offdiag_eq {i j : Config U L N} (hij : i ≠ j) :
    hamiltonian U L N i j = -∑ x : Site L, ∑ y ∈ nbrs x, hop U L N x y i j := by
  have hx (x : Site L) : hop U L N x x i j = 0 := by simp [hop, hij]
  simp only [hamiltonian, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.smul_apply, interaction_offdiag hij, Finset.sum_const_zero, smul_zero,
    add_zero, hx, zero_sub, Finset.sum_neg_distrib]

lemma hop_im (x y : Site L) (i j : Config U L N) : (hop U L N x y i j).im = 0 := by
  unfold hop
  split_ifs <;> simp

lemma hop_nonneg (x y : Site L) (i j : Config U L N) : 0 ≤ (hop U L N x y i j).re := by
  unfold hop
  split_ifs <;> simp
  positivity

lemma negative_of_hop {i j : Config U L N} {x y : Site L} (hn : y ∈ nbrs x)
    (hh : hop U L N x y i j ≠ 0) : (hamiltonian U L N i j).re < 0 := by
  have hyx : y ≠ x := Finset.ne_of_mem_erase hn
  have hij : i ≠ j := by
    rintro rfl
    exact hh (by simp [hop, hyx.symm, hyx])
  have hpos : 0 < (hop U L N x y i j).re := by
    refine lt_of_le_of_ne (hop_nonneg x y i j) ?_
    intro he
    exact hh (Complex.ext he.symm (hop_im x y i j))
  rw [offdiag_eq hij, Complex.neg_re, neg_neg_iff_pos]
  simp only [Complex.re_sum]
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hop_nonneg a b i j)
    ⟨x, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun b _ => hop_nonneg x b i j) ⟨y, hn, hpos⟩

abbrev SitePath (x y : Site L) :=
  Relation.ReflTransGen (fun a b : Site L => b ∈ nbrs a) x y

lemma shift_path (x : Site L) (i : Fin 3) (n : ℕ) : SitePath x (shift x i n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, shift, add_zero, Function.update_eq_self]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have he : shift x i n.succ = shift (shift x i n) i 1 := by
      funext j
      by_cases hj : j = i <;> simp [shift, hj, add_assoc]
    rw [he]
    by_cases h : shift (shift x i n) i 1 = shift x i n
    · rwa [h]
    exact Relation.ReflTransGen.tail ih (Finset.mem_erase.mpr
      ⟨h, Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩⟩)

lemma coordinate_path (x : Site L) (i : Fin 3) (v : ZMod L) :
    SitePath x (Function.update x i v) := by
  simpa only [ZMod.natCast_zmod_val, shift, add_sub_cancel] using
    shift_path x i (v - x i).val

lemma site_connected (x y : Site L) : SitePath x y := by
  let a := Function.update x 0 (y 0)
  let b := Function.update a 1 (y 1)
  have he : Function.update b 2 (y 2) = y := by
    funext i
    fin_cases i <;> simp [b, a, Function.update]
  have h := coordinate_path b 2 (y 2)
  rw [he] at h
  exact Relation.ReflTransGen.trans (coordinate_path x 0 (y 0))
    (Relation.ReflTransGen.trans (coordinate_path a 1 (y 1)) h)

/-- Move one particle along a bond and keep the other particles fixed. -/
def Step (s t : Sym (Site L) N) : Prop :=
  ∃ x : Site L, ∃ y ∈ nbrs x, ∃ r : Multiset (Site L),
    (s : Multiset (Site L)) = x ::ₘ r ∧ (t : Multiset (Site L)) = y ::ₘ r

lemma step_cons (z : Site L) {s t : Sym (Site L) N} (h : Step s t) :
    Step (z ::ₛ s) (z ::ₛ t) := by
  obtain ⟨x, y, hn, r, hs, ht⟩ := h
  refine ⟨x, y, hn, z ::ₘ r, ?_, ?_⟩
  · rw [Sym.coe_cons, hs, Multiset.cons_swap]
  · rw [Sym.coe_cons, ht, Multiset.cons_swap]

/-- First move one particle to its destination, then hold it fixed throughout
the path for the remaining particles. -/
lemma sym_connected (s t : Sym (Site L) N) : Relation.ReflTransGen Step s t := by
  induction N with
  | zero => rw [Subsingleton.elim s t]
  | succ n ih =>
    obtain ⟨x, s, rfl⟩ := Sym.exists_eq_cons_of_succ s
    obtain ⟨y, t, rfl⟩ := Sym.exists_eq_cons_of_succ t
    refine Relation.ReflTransGen.trans (b := y ::ₛ s) ?_ ?_
    · exact Relation.ReflTransGen.lift (r := fun a b : Site L => b ∈ nbrs a) (p := Step)
        (fun a => a ::ₛ s) (fun a b h => ⟨a, b, h, s, rfl, rfl⟩) x y (site_connected x y)
    · exact Relation.ReflTransGen.lift (r := Step) (p := Step) (Sym.cons y)
        (fun _ _ h => step_cons y h) s t (ih s t)

lemma negative_of_step {i j : Config U L N} (h : Step i.val j.val) :
    (hamiltonian U L N i j).re < 0 := by
  obtain ⟨x, y, hn, r, hi, hj⟩ := h
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hn).symm
  have he : (i.val : Multiset (Site L)) + {y} = (j.val : Multiset (Site L)) + {x} := by
    rw [add_comm, Multiset.singleton_add, add_comm, Multiset.singleton_add, hi, hj,
      Multiset.cons_swap]
  have hx : 0 < occ i x := by simp [occ, hi, Multiset.count_cons_self]
  have hy : 0 < occ j y := by simp [occ, hj, Multiset.count_cons_self]
  apply negative_of_hop hn
  simp only [hop, hxy, he, ↓reduceIte, Complex.ofReal_ne_zero]
  positivity

end HoppingGraph

open HoppingGraph

/-- The Hamiltonian is Hermitian in the occupation basis. -/
public theorem hamiltonian_hermitian (U : ℝ≥0∞) (L N : ℕ) [NeZero L] :
    (hamiltonian U L N).IsHermitian := by
  unfold IsHermitian hamiltonian
  simp only [mul_sub, mul_one, conjTranspose_add, conjTranspose_sum, conjTranspose_sub,
    conjTranspose_smul, conjTranspose_mul, hop_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_sub_distrib]
  rw [sum_hop_swap]

/-- Every off-diagonal entry is real and nonpositive. -/
public theorem hamiltonian_offdiag (U : ℝ≥0∞) (L N : ℕ) [NeZero L] :
    ∀ i j, i ≠ j → (hamiltonian U L N i j).im = 0 ∧ (hamiltonian U L N i j).re ≤ 0 := by
  intro i j hij
  rw [offdiag_eq hij]
  simp only [Complex.neg_im, Complex.im_sum, hop_im, Finset.sum_const_zero, neg_zero,
    Complex.neg_re, Complex.re_sum, neg_nonpos, true_and]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hop_nonneg x y i j

/-- Strictly negative matrix entries connect all configurations below full filling. -/
public theorem hamiltonian_connected (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (hN : N < L ^ 3) :
    ∀ i j, Relation.ReflTransGen (fun u v => (hamiltonian U L N u v).re < 0) i j := by
  intro i j
  by_cases hU : U = ⊤
  · subst U
    refine Relation.ReflTransGen.mono ?_ i j
      (hard_core_configurations_connected_proof L N hN i j)
    rintro u v ⟨x, y, hn, hh⟩
    exact negative_of_hop hn hh
  · let cfg : Sym (Site L) N → Config U L N := fun s => ⟨s, fun h => (hU h).elim⟩
    exact Relation.ReflTransGen.lift (r := Step) (p := fun u v => (hamiltonian U L N u v).re < 0)
      cfg (fun s t h => negative_of_step (i := cfg s) (j := cfg t) h)
      i.val j.val (sym_connected i.val j.val)

end BoseHubbard
