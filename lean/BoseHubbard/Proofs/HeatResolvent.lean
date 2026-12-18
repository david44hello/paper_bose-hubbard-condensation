-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! Recover a heat operator from a shifted inverse. The scalar function
at zero is zero, so the construction commutes with extension by zero
from the space of allowed configurations. -/

namespace BoseHubbard.Heat
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def kernel (T a x : ℝ) : ℝ := Real.exp (a / T) * expNegInvGlue (T * x)

lemma kernel_cont (T a : ℝ) : Continuous (kernel T a) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 1)).continuous.comp
    (continuous_const.mul continuous_id))

lemma kernel_zero (T a : ℝ) : kernel T a 0 = 0 := by simp [kernel]

lemma kernel_pos_arg (T a x : ℝ) (hT : 0 < T) (hx : 0 < x) :
    kernel T a x⁻¹ = Real.exp (-T⁻¹ * (x - a)) := by
  have hp := mul_pos hT (inv_pos.mpr hx)
  rw [kernel, expNegInvGlue, ite_eq_right (not_le.mpr hp), ← Real.exp_add]
  congr 1
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma real_smul (r : ℝ) (A : Matrix ι ι ℂ) : r • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

set_option maxHeartbeats 800000 in
lemma recover (B : Matrix ι ι ℂ) (hB : B.PosDef) (T a : ℝ) (hT : 0 < T) :
    cfc (kernel T a) B⁻¹ =
      NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • (B - (a : ℂ) • 1)) := by
  have hsa : IsSelfAdjoint B := hB.isHermitian
  have h := cfc_comp_inv (kernel T a) hB.isUnit.unit (kernel_cont T a).continuousOn hsa
  rw [Matrix.coe_units_inv, IsUnit.unit_spec] at h
  rw [← h]
  have hval : Set.EqOn (fun x : ℝ => kernel T a x⁻¹)
      (fun x : ℝ => Real.exp (-T⁻¹ * (x-a))) (spectrum ℝ B) := by
    intro x hx
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact kernel_pos_arg T a _ hT (hB.eigenvalues_pos i)
  rw [cfc_congr hval, cfc_comp' Real.exp (fun x => -T⁻¹ * (x-a)) B
    (by fun_prop) (by fun_prop) hsa, cfc_const_mul (-T⁻¹) (fun x : ℝ => x - a) B,
    cfc_sub (fun x : ℝ => x) (fun _ => a) B, cfc_id' ℝ B hsa, cfc_const a B hsa,
    Algebra.algebraMap_eq_smul_one, real_smul a, real_smul]
  exact CFC.real_exp_eq_normedSpace_exp (by
    apply Matrix.IsHermitian.isSelfAdjoint
    exact (hB.isHermitian.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))).smul
      (by simp [IsSelfAdjoint]))

lemma tendsto_kernel [Nonempty ι] (T a : ℝ) (f : ℝ → Matrix ι ι ℂ)
    (M : Matrix ι ι ℂ) (hm : M.IsHermitian) (hf : Tendsto f atTop (𝓝 M))
    (hsa : ∀ᶠ u in atTop, (f u).IsHermitian) :
    Tendsto (fun u => cfc (kernel T a) (f u)) atTop (𝓝 (cfc (kernel T a) M)) := by
  have hc : ContinuousOn (cfc (kernel T a)) {X : Matrix ι ι ℂ | IsSelfAdjoint X} :=
    ContinuousOn.cfc_of_mem_nhdsSet (a := id) (s := Set.univ) (kernel T a)
      Filter.univ_mem continuousOn_id (fun _ h => h) (kernel_cont T a).continuousOn
  exact (hc.continuousWithinAt (show IsSelfAdjoint M from hm)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hf, hsa⟩)

def cornerHom (J : Matrix ι κ ℂ) (h : Jᴴ * J = 1) :
    Matrix κ κ ℂ →⋆ₙₐ[ℝ] Matrix ι ι ℂ where
  toFun X := J * X * Jᴴ
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    change J * (X * Y) * Jᴴ = J * X * Jᴴ * (J * Y * Jᴴ)
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, h, Matrix.one_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_star' X := by simp only [star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma corner_self (J : Matrix ι κ ℂ) (M : Matrix κ κ ℂ) (hm : M.IsHermitian) :
    (J * M * Jᴴ).IsHermitian := by
  simp [IsHermitian, hm.eq, Matrix.mul_assoc]

lemma kernel_corner (J : Matrix ι κ ℂ) (h : Jᴴ * J = 1) (M : Matrix κ κ ℂ)
    (hm : M.IsHermitian) (T a : ℝ) :
    cfc (kernel T a) (J * M * Jᴴ) = J * cfc (kernel T a) M * Jᴴ := by
  have hc : Continuous (cornerHom J h) := by
    change Continuous (fun X : Matrix κ κ ℂ => J * X * Jᴴ)
    fun_prop
  have he := (cornerHom J h).map_cfcₙ (kernel T a) M (kernel_cont T a).continuousOn
    (kernel_zero T a) hc hm.isSelfAdjoint (corner_self J M hm).isSelfAdjoint
  rw [cfcₙ_eq_cfc (kernel_cont T a).continuousOn (kernel_zero T a),
    cfcₙ_eq_cfc (kernel_cont T a).continuousOn (kernel_zero T a)] at he
  exact he.symm

/-- A sufficiently large shift makes the free Hamiltonian strictly positive. -/
public theorem exists_shift (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    ∃ a : ℝ, (A + (a : ℂ) • 1).PosDef := by
  let a := (∑ i, |ha.eigenvalues i|) + 1
  refine ⟨a, ?_⟩
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ ha.eigenvalues)
  have hd : (D + (a : ℂ) • 1).PosDef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add, posDef_diagonal_iff]
    intro i
    have hi := Finset.single_le_sum (f := fun j => |ha.eigenvalues j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hp : 0 < ha.eigenvalues i + a := by
      dsimp [a]
      linarith [neg_le_abs (ha.eigenvalues i)]
    simpa [RCLike.ofReal_eq_complex_ofReal] using
      ((RCLike.ofReal_pos (K := ℂ)).mpr hp)
  let U := ha.eigenvectorUnitary
  have hi : Function.Injective (fun v => v ᵥ* (U : Matrix ι ι ℂ)) := by
    intro v w hv
    have h := congrArg (fun z => z ᵥ* star (U : Matrix ι ι ℂ)) hv
    simpa only [vecMul_vecMul, U.property.2, vecMul_one] using h
  have hconj := hd.mul_mul_conjTranspose_same hi
  rw [← star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, U.property.2] at hconj
  have he := ha.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at he
  rw [he]
  exact hconj

/-- Pass from convergence of the shifted resolvents to convergence of the
heat operators, allowing the limiting inverse to be singular. -/
public theorem exp_of_inverse_limit [Nonempty ι] (T a : ℝ) (hT : 0 < T)
    (J : Matrix ι κ ℂ) (hj : Jᴴ * J = 1)
    (B : ℝ → Matrix ι ι ℂ) (C : Matrix κ κ ℂ)
    (hb : ∀ᶠ u in atTop, (B u).PosDef) (hc : C.PosDef)
    (hlim : Tendsto (fun u => (B u)⁻¹) atTop (𝓝 (J * C⁻¹ * Jᴴ))) :
    Tendsto (fun u => NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • (B u - (a : ℂ) • 1))) atTop
      (𝓝 (J * NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • (C - (a : ℂ) • 1)) * Jᴴ)) := by
  have ht := tendsto_kernel T a _ _ (corner_self J _ hc.inv.isHermitian) hlim
    (hb.mono fun _ hu => hu.inv.isHermitian)
  rw [kernel_corner J hj _ hc.inv.isHermitian, recover _ hc T a hT] at ht
  exact ht.congr' (hb.mono fun u hu => recover _ hu T a hT)

end
end BoseHubbard.Heat
