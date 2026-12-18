-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import BoseHubbard.Proofs.HoppingGraph
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith

/-! Nonnegativity of the entries of the one-particle density matrix.
Shift the negative Hamiltonian by a scalar so that every entry of the
exponential series is nonnegative. -/

open Matrix NormedSpace
open scoped ComplexOrder ENNReal

namespace BoseHubbard
namespace Entrywise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma power_nonneg (K : Matrix ι ι ℂ) (hK : ∀ i j, 0 ≤ K i j) (n : ℕ) :
    ∀ i j, 0 ≤ (K ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hK k j)

open scoped Matrix.Norms.Operator in
lemma exp_nonneg (K : Matrix ι ι ℂ) (hK : ∀ i j, 0 ≤ K i j) (i j : ι) :
    0 ≤ exp K i j := by
  have h := exp_series_hasSum_exp' (𝕂 := ℝ) K
  have ht := ((continuous_id.matrix_elem i j).tendsto _).comp h
  apply ge_of_tendsto ht
  filter_upwards with s
  simp only [Function.comp_apply, id, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_nonneg
  intro n _
  rw [Complex.real_smul]
  exact mul_nonneg (by simp) (power_nonneg K hK n i j)

lemma shifted_exp (K : Matrix ι ι ℂ) (hk : K.IsHermitian) (hoff : ∀ i j, i ≠ j → 0 ≤ K i j)
    (i j : ι) : 0 ≤ exp K i j := by
  let a := ∑ l, |(K l l).re|
  let B := K + (a : ℂ) • (1 : Matrix ι ι ℂ)
  have hb (l m : ι) : 0 ≤ B l m := by
    by_cases he : l = m
    · subst m
      have h : -(K l l).re ≤ a :=
        (neg_le_abs _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (K k k).re)
          (Finset.mem_univ l))
      have him := Complex.conj_eq_iff_im.mp (hk.apply l l)
      simp [B, Complex.nonneg_iff, him]
      linarith
    · simpa [B, he] using hoff l m he
  have he : K = ((-a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + B := by
    simp [B, add_comm K]
  have hc : Commute (((-a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) B :=
    (Commute.one_left _).smul_left _
  rw [he, Matrix.exp_add_of_commute _ _ hc, ← diagonal_one, ← diagonal_smul,
    Matrix.exp_diagonal, diagonal_mul, Pi.coe_exp, Pi.smul_apply, smul_eq_mul, mul_one,
    ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  exact mul_nonneg (Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact (Real.exp_pos _).le, by rw [Complex.ofReal_im]⟩)
    (exp_nonneg B hb i j)

lemma positive_heat (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) (hT : 0 < T) :
    ∀ i j, 0 ≤ exp (((-T⁻¹ : ℝ) : ℂ) • hamiltonian U L N) i j := by
  apply shifted_exp _ ((hamiltonian_hermitian U L N).smul (by simp [IsSelfAdjoint]))
  intro i j hij
  obtain ⟨him, hre⟩ := hamiltonian_offdiag U L N i j hij
  rw [Matrix.smul_apply, smul_eq_mul, Complex.nonneg_iff, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hT.le)) hre, rfl⟩

end Entrywise

public theorem oneBody_nonneg (U : ℝ≥0∞) (L N : ℕ) [NeZero L] (T : ℝ) (hT : 0 < T)
    (x y : Site L) : 0 ≤ (oneBody U L N T x y).re := by
  have h := Entrywise.positive_heat U L N T hT
  let M := exp (((-T⁻¹ : ℝ) : ℂ) • hamiltonian U L N)
  have hhop (i j : Config U L N) : 0 ≤ hop U L N y x i j := by
    unfold hop
    split_ifs <;> simp [Complex.nonneg_iff]
    positivity
  have hd : 0 ≤ trace M := Finset.sum_nonneg fun i _ => h i i
  have hn : 0 ≤ trace (M * hop U L N y x) := by
    apply Finset.sum_nonneg
    intro i _
    rw [diag_apply, mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h i k) (hhop k i)
  obtain ⟨hnr, hni⟩ := Complex.nonneg_iff.mp hn
  obtain ⟨hdr, hdi⟩ := Complex.nonneg_iff.mp hd
  change 0 ≤ (trace (M * hop U L N y x) / trace M).re
  rw [Complex.div_re, ← hni, ← hdi]
  exact add_nonneg (div_nonneg (mul_nonneg hnr hdr) (Complex.normSq_nonneg _)) (by simp)

end BoseHubbard
