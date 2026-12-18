-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Proofs.HeatResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! An infinite diagonal penalty restricts a finite Gibbs average to the
zero-penalty coordinates. Rescale each penalized row by the reciprocal
penalty before inverting. This gives a nonsingular limiting system. -/

open Matrix Filter Topology
open scoped ComplexOrder

namespace BoseHubbard.Penalty
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def inclusion (e : κ ↪ ι) : Matrix ι κ ℂ := fun i j => if i = e j then 1 else 0

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma adjoint_entry (e : κ ↪ ι) (i : ι) (j : κ) :
    (inclusion e)ᴴ j i = if i = e j then 1 else 0 := by
  simp [conjTranspose_apply, inclusion]

omit [Fintype κ] [DecidableEq κ] in
lemma compress (e : κ ↪ ι) (A : Matrix ι ι ℂ) :
    (inclusion e)ᴴ * A * inclusion e = A.submatrix e e := by
  ext i j
  simp only [mul_apply, adjoint_entry, show ∀ x y, inclusion e x y =
    if x = e y then (1 : ℂ) else 0 from fun _ _ => rfl]
  simp [ite_mul, mul_ite]

omit [Fintype κ] in
lemma isometry (e : κ ↪ ι) : (inclusion e)ᴴ * inclusion e = 1 := by
  simpa only [Matrix.mul_one, Matrix.submatrix_one e e.injective] using
    compress e (1 : Matrix ι ι ℂ)

omit [Fintype ι] [DecidableEq κ] in
lemma projection (e : κ ↪ ι) (w : ι → ℝ) (hz : ∀ i, w i = 0 ↔ i ∈ Set.range e) :
    inclusion e * (inclusion e)ᴴ = diagonal (fun i => if w i = 0 then 1 else 0) := by
  ext i j
  rw [mul_apply, diagonal_apply]
  by_cases hi : w i = 0
  · obtain ⟨x, rfl⟩ := (hz i).mp hi
    rw [Finset.sum_eq_single x]
    · simp [inclusion, hi, eq_comm]
    · intro y _ hne
      simp [inclusion, e.injective.ne (Ne.symm hne)]
    · simp
  · have hn : ∀ x, i ≠ e x := fun x he => hi ((hz i).mpr ⟨x, he.symm⟩)
    simp [inclusion, hn, hi]

def scaleRows (w : ι → ℝ) (u : ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i => if w i = 0 then 1 else ((u⁻¹ / w i : ℝ) : ℂ))

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma scale_limit (w : ι → ℝ) :
    Tendsto (scaleRows w) atTop
      (𝓝 (diagonal (fun i => if w i = 0 then (1 : ℂ) else 0))) := by
  apply (continuous_id.matrix_diagonal.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases h : w i = 0
  · simp [h]
  · simpa only [h, ite_false, dite_false, Function.comp_def, zero_div, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const (w i))

omit [Fintype κ] [DecidableEq κ] in
lemma scaled_penalty (w : ι → ℝ) (u : ℝ) (hu : 0 < u) :
    scaleRows w u * ((u : ℂ) • diagonal (fun i => (w i : ℂ))) =
      1 - diagonal (fun i => if w i = 0 then 1 else 0) := by
  ext i j
  rw [scaleRows, diagonal_mul, Matrix.smul_apply, smul_eq_mul, diagonal_apply, Matrix.sub_apply,
    Matrix.one_apply, diagonal_apply]
  by_cases h : i = j
  · subst j
    by_cases hw : w i = 0
    · simp [hw]
    · have huu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hww : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      simp [hw]
      field_simp
  · simp [h]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma shifted_pos (B : Matrix ι ι ℂ) (hb : B.PosDef)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℝ) (hu : 0 < u) :
    (B + (u : ℂ) • diagonal (fun i => (w i : ℂ))).PosDef := by
  apply hb.add_posSemidef
  rw [← diagonal_smul, posSemidef_diagonal_iff]
  intro i
  simpa [RCLike.ofReal_eq_complex_ofReal] using
    ((RCLike.ofReal_nonneg (K := ℂ)).mpr (mul_nonneg hu.le (hw i)))

lemma inverse_equation (J : Matrix ι κ ℂ) (hj : Jᴴ * J = 1)
    (B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) (hcomp : Jᴴ * B * J = C)
    (hc : IsUnit C) :
    (J * Jᴴ * B + (1 - J * Jᴴ)) * (J * C⁻¹ * Jᴴ) = J * Jᴴ := by
  have h₁ : J * Jᴴ * B * J = J * C := by
    rw [← hcomp, Matrix.mul_assoc J, Matrix.mul_assoc J]
  have h₂ : (1 - J * Jᴴ) * J = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hj, Matrix.mul_one, sub_self]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.add_mul, h₁, h₂, add_zero,
    Matrix.mul_assoc J C, Matrix.mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hc),
    Matrix.mul_one]

omit [Fintype κ] [DecidableEq κ] in
lemma limit_system (P B M : Matrix ι ι ℂ) (h : (P * B + (1 - P)) * M = P) :
    IsUnit (P * B + (1 - P)) := by
  refine IsUnit.of_mul_eq_one (1 - M * B + M) ?_
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, h]
  abel

omit [Fintype κ] [DecidableEq κ] in
lemma solve_limit (X D : ℝ → Matrix ι ι ℂ) (Y P M : Matrix ι ι ℂ)
    (hx : Tendsto X atTop (𝓝 Y)) (hd : Tendsto D atTop (𝓝 P))
    (hy : IsUnit Y) (he : Y * M = P) (R : ℝ → Matrix ι ι ℂ)
    (hr : ∀ᶠ u in atTop, X u * R u = D u) :
    Tendsto R atTop (𝓝 M) := by
  have hdet := (isUnit_iff_isUnit_det Y).mp hy
  have hcinv : ContinuousAt Inv.inv Y := continuousAt_matrix_inv Y
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet.ne_zero)
  have ht := (hcinv.tendsto.comp hx).mul hd
  have hid : Y⁻¹ * P = M := by
    rw [← he, ← mul_assoc, Matrix.nonsing_inv_mul Y hdet, one_mul]
  rw [hid] at ht
  apply ht.congr'
  have hu := (continuous_id.matrix_det.tendsto Y).comp hx
  filter_upwards [hr, hu.eventually_ne hdet.ne_zero] with u hru hxu
  change (X u)⁻¹ * D u = R u
  rw [← hru, ← mul_assoc, Matrix.nonsing_inv_mul (X u) (isUnit_iff_ne_zero.mpr hxu), one_mul]

lemma inverse_limit (e : κ ↪ ι) (B : Matrix ι ι ℂ) (hb : B.PosDef)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, w i = 0 ↔ i ∈ Set.range e) :
    Tendsto (fun u : ℝ => (B + (u : ℂ) • diagonal (fun i => (w i : ℂ)))⁻¹) atTop
      (𝓝 (inclusion e * (B.submatrix e e)⁻¹ * (inclusion e)ᴴ)) := by
  let J := inclusion e
  let P := J * Jᴴ
  let X := fun u => scaleRows w u * B + (1 - P)
  have hD : Tendsto (scaleRows w) atTop (𝓝 P) := by
    dsimp [P, J]
    rw [projection e w hz]
    exact scale_limit w
  have he := inverse_equation J (isometry e) B _ (compress e B) (hb.submatrix e.injective).isUnit
  refine solve_limit X (scaleRows w) _ P _ ((hD.mul_const B).add_const (1 - P)) hD
    (limit_system _ _ _ he) he _ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hxu : X u = scaleRows w u * (B + (u : ℂ) • diagonal (fun i => (w i : ℂ))) := by
    rw [Matrix.mul_add, scaled_penalty w u hu]
    dsimp [X, P, J]
    rw [projection e w hz]
  rw [hxu, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (shifted_pos B hb w hw u hu).isUnit), Matrix.mul_one]

lemma heat_limit [Nonempty ι] (e : κ ↪ ι) (A : Matrix ι ι ℂ) (ha : A.IsHermitian)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, w i = 0 ↔ i ∈ Set.range e)
    (T : ℝ) (hT : 0 < T) :
    Tendsto (fun u : ℝ => NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) •
      (A + (u : ℂ) • diagonal (fun i => (w i : ℂ))))) atTop
      (𝓝 (inclusion e * NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • A.submatrix e e) * (inclusion e)ᴴ)) := by
  obtain ⟨a, ha'⟩ := Heat.exists_shift A ha
  let B := A + (a : ℂ) • (1 : Matrix ι ι ℂ)
  let W := diagonal (fun i => (w i : ℂ))
  have hh := Heat.exp_of_inverse_limit T a hT (inclusion e) (isometry e)
    (fun u => B + (u : ℂ) • W) (B.submatrix e e)
    ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => shifted_pos B ha' w hw u hu)
    (ha'.submatrix e.injective) (inverse_limit e B ha' w hw hz)
  have hc : B.submatrix e e - (a : ℂ) • 1 = A.submatrix e e := by
    simp only [B, submatrix_add, submatrix_smul, Pi.add_apply, Pi.smul_apply,
      submatrix_one e e.injective, add_sub_cancel_right]
  rw [hc] at hh
  apply hh.congr'
  filter_upwards with u
  rw [show B + (u : ℂ) • W - (a : ℂ) • (1 : Matrix ι ι ℂ) = A + (u : ℂ) • W from by
    dsimp [B]; abel]

omit [Fintype κ] [DecidableEq κ] in
lemma trace_exp_ne_zero [Nonempty ι] (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    trace (NormedSpace.exp K) ≠ 0 := by
  let D := (1 / 2 : ℂ) • K
  have hd : D.IsHermitian := hK.smul (by simp [IsSelfAdjoint])
  have he : D + D = K := by
    rw [show D = (1 / 2 : ℂ) • K from rfl, ← add_smul]
    norm_num
  have hp : (NormedSpace.exp K).PosSemidef := by
    rw [← he, Matrix.exp_add_of_commute D D (Commute.refl _)]
    simpa only [hd.exp.eq] using posSemidef_conjTranspose_mul_self (NormedSpace.exp D)
  exact fun h => (Matrix.isUnit_exp K).ne_zero (hp.trace_eq_zero_iff.mp h)

omit [DecidableEq κ] in
lemma numerator (e : κ ↪ ι) (M : Matrix κ κ ℂ) (D : Matrix ι ι ℂ) :
    trace (inclusion e * M * (inclusion e)ᴴ * D) = trace (M * D.submatrix e e) := by
  rw [Matrix.mul_assoc (inclusion e) M, Matrix.mul_assoc (inclusion e),
    trace_mul_comm (inclusion e), Matrix.mul_assoc M, Matrix.mul_assoc M,
    compress]

/-- A positive energy penalty tending to infinity imposes the restriction to
its zero set on both the Hamiltonian and the observable. -/
public theorem gibbs_limit [Nonempty ι] [Nonempty κ] (e : κ ↪ ι) (A : Matrix ι ι ℂ)
    (ha : A.IsHermitian) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, w i = 0 ↔ i ∈ Set.range e) (T : ℝ) (hT : 0 < T) (D : Matrix ι ι ℂ) :
    Tendsto (fun u : ℝ =>
      gibbsExpect (A + (u : ℂ) • diagonal (fun i => (w i : ℂ))) D T) atTop
      (𝓝 (gibbsExpect (A.submatrix e e) (D.submatrix e e) T)) := by
  let K := ((-T⁻¹ : ℝ) : ℂ) • A.submatrix e e
  have hk : K.IsHermitian := (ha.submatrix e).smul (by simp [IsSelfAdjoint])
  have ht := heat_limit e A ha w hw hz T hT
  have htr : Continuous (trace : Matrix ι ι ℂ → ℂ) := continuous_id.matrix_trace
  have hden := (htr.tendsto _).comp ht
  have hnum := (htr.tendsto _).comp (ht.mul_const D)
  rw [numerator] at hnum
  rw [trace_mul_cycle, isometry, Matrix.one_mul] at hden
  exact hnum.div hden (trace_exp_ne_zero K hk)

end
end BoseHubbard.Penalty
