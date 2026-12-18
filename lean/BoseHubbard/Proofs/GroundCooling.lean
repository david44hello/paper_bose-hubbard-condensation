-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The zero-temperature limit of the Gibbs expectation for a simple ground state. -/

namespace BoseHubbard

open Matrix Filter Topology

namespace GroundCooling

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

lemma shift_posSemidef (m : ℝ) (hm : ∀ i, m ≤ hH.eigenvalues i) :
    (H - (m : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hd : (D - (m : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simpa [RCLike.ofReal_eq_complex_ofReal, Complex.nonneg_iff] using hm i
  have h := hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [← star_eq_conjTranspose, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hH.eigenvectorUnitary.property.2] at h
  rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact h

lemma eigenvector_norm (i : ι) :
    star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  change (star U * U) i i = 1
  rw [show star U * U = 1 from hH.eigenvectorUnitary.property.1, one_apply_eq]

/-- The shifted quadratic form gives the Rayleigh inequality at a minimizing eigenvector. -/
lemma ground_of_min (i : ι) (hi : ∀ j, hH.eigenvalues i ≤ hH.eigenvalues j) :
    IsGroundVector H ⇑(hH.eigenvectorBasis i) := by
  refine ⟨?_, fun φ => ?_⟩
  · intro he
    have h := eigenvector_norm hH i
    simp [he] at h
  · have h := (Complex.nonneg_iff.mp
      ((shift_posSemidef hH _ hi).dotProduct_mulVec_nonneg φ)).1
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at h
    rw [eigenvector_norm, Complex.one_re, mul_one]
    rw [hH.eigenvalues_eq i] at h
    exact h

omit [DecidableEq ι] in
lemma groundExpect_smul (A : Matrix ι ι ℂ) (ψ : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    groundExpect A (c • ψ) = groundExpect A ψ := by
  simp only [groundExpect, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ (star_ne_zero.mpr hc)]

open NormedSpace in
/-- In the energy basis, the Gibbs expectation averages the diagonal entries of the observable. -/
lemma gibbs_spectral (A : Matrix ι ι ℂ) (T : ℝ) :
    gibbsExpect H A T =
      (∑ i, (Real.exp (-T⁻¹ * hH.eigenvalues i) : ℂ) *
        (star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)))) /
      (∑ i, (Real.exp (-T⁻¹ * hH.eigenvalues i) : ℂ)) := by
  let U := hH.eigenvectorUnitary
  let d : ι → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  let c : ℂ := ↑(-T⁻¹ : ℝ)
  let w (i : ι) : ℂ := Real.exp (-T⁻¹ * hH.eigenvalues i)
  have hdiag : c • H = (U : Matrix ι ι ℂ) * diagonal (c • d) * star (U : Matrix ι ι ℂ) := by
    rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, diagonal_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hexp : exp (c • H) = (U : Matrix ι ι ℂ) * diagonal w * star (U : Matrix ι ι ℂ) := by
    have he : exp (c • d) = w := by
      funext i
      simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, c, d, w, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp]
    have h := (congrArg exp hdiag).trans (Matrix.exp_units_conj (Unitary.toUnits U)
      (diagonal (c • d)))
    rw [Matrix.exp_diagonal, he] at h
    exact h
  have hden : trace (exp (c • H)) = ∑ i, w i := by
    rw [hexp, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  -- Cycle the trace to put the diagonal weights to the left of the conjugated observable.
  unfold gibbsExpect
  rw [hden, hexp, Matrix.mul_assoc (U : Matrix ι ι ℂ), Matrix.mul_assoc (U : Matrix ι ι ℂ),
    trace_mul_comm (U : Matrix ι ι ℂ), Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, diagonal_mul]
  rfl

/-- After shifting the energy by its minimum, only minimum-energy terms survive. -/
lemma tendsto_weight {m e : ℝ} (h : m ≤ e) :
    Tendsto (fun T : ℝ => (Real.exp ((m - e) * T⁻¹) : ℂ)) (𝓝[>] 0)
      (𝓝 (if e = m then 1 else 0)) := by
  rcases h.eq_or_lt with he | he
  · subst e
    simp
  · rw [ite_eq_right he.ne']
    have ht : Tendsto (fun T : ℝ => (m - e) * T⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr he)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ht)

omit [DecidableEq ι] in
/-- A finite Gibbs average converges to the common value at every minimizing index. -/
lemma tendsto_average (E : ι → ℝ) (a : ι → ℂ) (k : ι) (hmin : ∀ i, E k ≤ E i)
    (z : ℂ) (hz : ∀ i, E i = E k → a i = z) :
    Tendsto (fun T : ℝ =>
      (∑ i, (Real.exp (-T⁻¹ * E i) : ℂ) * a i) / ∑ i, (Real.exp (-T⁻¹ * E i) : ℂ))
      (𝓝[>] 0) (𝓝 z) := by
  let w (i : ι) (T : ℝ) : ℂ := Real.exp ((E k - E i) * T⁻¹)
  let p (i : ι) : ℂ := if E i = E k then 1 else 0
  have hw (i : ι) : Tendsto (w i) (𝓝[>] 0) (𝓝 (p i)) := tendsto_weight (hmin i)
  have hden : (∑ i, p i) ≠ 0 := by
    unfold p
    rw [Finset.sum_boole, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨k, by simp⟩
  have hnum : (∑ i, p i * a i) = z * ∑ i, p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : E i = E k
    · simp [p, hi, hz i hi]
    · simp [p, hi]
  have ht := (tendsto_finsetSum Finset.univ (fun i _ => (hw i).mul_const (a i))).div
    (tendsto_finsetSum Finset.univ (fun i _ => hw i)) hden
  rw [hnum, mul_div_cancel_right₀ _ hden] at ht
  -- The shift multiplies both sums by the same nonzero factor.
  apply ht.congr'
  filter_upwards with T
  have hc : (Real.exp (T⁻¹ * E k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hshift (i : ι) :
      w i T = (Real.exp (T⁻¹ * E k) : ℂ) * (Real.exp (-T⁻¹ * E i) : ℂ) := by
    unfold w
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_mul, neg_mul, ← sub_eq_add_neg,
      mul_comm (E k), mul_comm (E i)]
  simp only [Pi.div_apply, hshift, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

end GroundCooling

open GroundCooling

/-- For a unique ground state up to scaling, cooling gives its vector expectation. -/
public theorem cooling_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ψ : ι → ℂ)
    (hψ : IsGroundVector H ψ)
    (huniq : ∀ φ, IsGroundVector H φ → ∃ c : ℂ, φ = c • ψ)
    (A : Matrix ι ι ℂ) :
    Tendsto (fun T : ℝ => gibbsExpect H A T) (𝓝[>] 0) (𝓝 (groundExpect A ψ)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hψ.1 (funext fun i => isEmptyElim i)
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  simp_rw [gibbs_spectral hH A]
  apply tendsto_average hH.eigenvalues _ k (fun i => hk i (Finset.mem_univ i))
  intro i hi
  have hg := ground_of_min hH i (fun j => hi.trans_le (hk j (Finset.mem_univ j)))
  obtain ⟨c, hc⟩ := huniq _ hg
  have hc0 : c ≠ 0 := by
    intro h
    exact hg.1 (by rw [hc, h, zero_smul])
  rw [← groundExpect_smul A ψ hc0, ← hc]
  simp only [groundExpect, eigenvector_norm, div_one]

end BoseHubbard
