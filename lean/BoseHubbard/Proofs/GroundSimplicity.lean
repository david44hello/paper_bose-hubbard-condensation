-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Simplicity of the ground energy

For a Hermitian matrix with real nonpositive off-diagonal entries, taking coordinatewise
absolute values preserves the kernel after shifting by the ground energy. A zero coordinate
then propagates along negative entries. Connectivity makes evaluation at any one coordinate
injective on this kernel.
-/

namespace BoseHubbard

open Matrix

namespace GroundSimplicity

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] {H K : Matrix ι ι ℂ}

/-- A nonpositive real part of the quadratic form forces a vector into the kernel. -/
private theorem mulVec_eq_zero (hK : K.PosSemidef) {v : ι → ℂ}
    (hv : (star v ⬝ᵥ (K *ᵥ v)).re ≤ 0) : K *ᵥ v = 0 := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg v)
  exact hK.dotProduct_mulVec_zero_iff.mp (Complex.ext (le_antisymm hv hre) him.symm)

/-- Shifting by the minimum Rayleigh quotient puts all minimizers in the same kernel. -/
private theorem ground_shift [DecidableEq ι] (hH : H.IsHermitian)
    {ψ : ι → ℂ} (hψ : IsGroundVector H ψ) :
    ∃ E : ℝ, (H - (E : ℂ) • 1).PosSemidef ∧
      ∀ x, IsGroundVector H x → (H - (E : ℂ) • 1) *ᵥ x = 0 := by
  have hd : 0 < (star ψ ⬝ᵥ ψ).re :=
    (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hψ.1)).1
  let E := (star ψ ⬝ᵥ (H *ᵥ ψ)).re / (star ψ ⬝ᵥ ψ).re
  let K := H - (E : ℂ) • 1
  have hform (x : ι → ℂ) :
      (star x ⬝ᵥ (K *ᵥ x)).re = (star x ⬝ᵥ (H *ᵥ x)).re - E * (star x ⬝ᵥ x).re := by
    unfold K
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  have hHerm : K.IsHermitian := hH.sub (isHermitian_one.smul (Complex.conj_ofReal E))
  have hK : K.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hreal : IsSelfAdjoint (star x ⬝ᵥ (K *ᵥ x)) := hHerm.star_dotProduct_mulVec_comm x x
    rw [← Complex.re_nonneg_iff_nonneg hreal, hform, sub_nonneg]
    unfold E
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact hψ.2 x
  refine ⟨E, hK, fun x hx ↦ mulVec_eq_zero hK ?_⟩
  rw [hform, sub_nonpos]
  unfold E
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  exact hx.2 ψ

/-- The diagonal term is unchanged, and each off-diagonal term can only decrease. -/
private theorem term_le (a z w : ℂ) (h : z = w ∨ a.im = 0 ∧ a.re ≤ 0) :
    (star (‖z‖ : ℂ) * (a * (‖w‖ : ℂ))).re ≤ (star z * (a * w)).re := by
  rw [mul_left_comm, mul_left_comm (star z) a, Complex.star_def, Complex.conj_ofReal]
  rcases h with rfl | ⟨him, hre⟩
  · rw [Complex.conj_mul', pow_two]
  · have hzw : (star z * w).re ≤ ‖z‖ * ‖w‖ := by
      simpa only [norm_mul, norm_star] using Complex.re_le_norm (star z * w)
    have ha : a = (a.re : ℂ) := Complex.ext rfl him
    rw [← Complex.ofReal_mul, ha, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonpos_left hzw hre

private theorem norm_mem_kernel (hK : K.PosSemidef)
    (hoff : ∀ i j, i ≠ j → (K i j).im = 0 ∧ (K i j).re ≤ 0)
    {v : ι → ℂ} (hv : K *ᵥ v = 0) :
    K *ᵥ (fun i ↦ (‖v i‖ : ℂ)) = 0 := by
  apply mulVec_eq_zero hK
  calc
    _ ≤ (star v ⬝ᵥ (K *ᵥ v)).re := by
      simp only [mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ term_le _ _ _ ?_
      by_cases hij : i = j
      · exact Or.inl (congrArg v hij)
      · exact Or.inr (hoff i j hij)
    _ = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]

/-- At a vanishing coordinate every term of the row sum is nonpositive. -/
private theorem zero_of_zero_entry
    (hoff : ∀ i j, i ≠ j → (H i j).im = 0 ∧ (H i j).re ≤ 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun u v => (H u v).re < 0) i j)
    {v : ι → ℂ} {E : ℂ}
    (hv : H *ᵥ (fun i ↦ (‖v i‖ : ℂ)) = E • (fun i ↦ (‖v i‖ : ℂ)))
    {i : ι} (hi : v i = 0) : v = 0 := by
  funext j
  change v j = 0
  induction hconn i j with
  | refl => exact hi
  | @tail k j _ hkj hk =>
    have hsum := congrArg Complex.re (congrFun hv k)
    simp only [mulVec, dotProduct, Complex.re_sum, Complex.re_mul_ofReal, Pi.smul_apply,
      smul_eq_mul, hk, norm_zero, mul_zero] at hsum
    have hnonpos (l : ι) (_ : l ∈ Finset.univ) : (H k l).re * ‖v l‖ ≤ 0 := by
      by_cases hkl : k = l
      · subst l
        simp [hk]
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff k l hkl).2 (norm_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum j (Finset.mem_univ j)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hkj.ne)

end GroundSimplicity

open GroundSimplicity in
/-- For real nonpositive off-diagonal entries with connected negative entries,
every ground vector is a scalar multiple of any fixed ground vector. -/
public theorem ground_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hoff : ∀ i j, i ≠ j → (H i j).im = 0 ∧ (H i j).re ≤ 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun u v => (H u v).re < 0) i j)
    (ψ : ι → ℂ) (hψ : IsGroundVector H ψ) :
    ∀ φ, IsGroundVector H φ → ∃ c : ℂ, φ = c • ψ := by
  obtain ⟨E, hK, hker⟩ := ground_shift hH hψ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ.1
  intro φ hφ
  -- Cancel the chosen coordinate while staying in the kernel of the shifted matrix.
  let c := φ i / ψ i
  let v := φ - c • ψ
  have hv : (H - (E : ℂ) • 1) *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_smul, hker φ hφ, hker ψ hψ, smul_zero, sub_zero]
  have habs := norm_mem_kernel hK (by
    intro j k hjk
    simpa only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hjk, smul_zero, sub_zero]
      using hoff j k hjk) hv
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at habs
  refine ⟨c, sub_eq_zero.mp (zero_of_zero_entry hoff hconn habs (i := i) ?_)⟩
  exact sub_eq_zero.mpr (div_mul_cancel₀ (φ i) hi).symm

end BoseHubbard
