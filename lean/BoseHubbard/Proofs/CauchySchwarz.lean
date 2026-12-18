-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# A Cauchy–Schwarz lower bound on the total mass

Let `μ` be a finite measure and `ν` a σ-finite measure with `ν ≪ μ`. If `ν` has total mass at
least `υ / 2` and the square of the density `dν/dμ` has `μ`-integral at most `C`, then
`μ` has total mass at least `υ² / (4 C)`.

The proof writes the total mass of `ν` as the integral of its density, applies the
Cauchy–Schwarz inequality for lower Lebesgue integrals (Hölder with exponents `2` and `2`,
applied to the constant function `1` and the density), and divides by `4 C`. All arithmetic is in
`ℝ≥0∞`, where the degenerate cases `C = 0` and `C = ⊤` are covered by the same argument.
-/

@[expose] public section

namespace BoseHubbard

open scoped ENNReal
open MeasureTheory

/-- Cauchy–Schwarz for lower Lebesgue integrals against the constant function `1`:
`(∫⁻ f dμ)² ≤ μ(univ) · ∫⁻ f² dμ`. -/
theorem h5_sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (∫⁻ ω, f ω ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ ω, f ω ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := f) aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_two, one_pow] at h
  calc (∫⁻ ω, f ω ∂μ) ^ 2
      ≤ ((μ Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ ω, f ω ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = μ Set.univ * ∫⁻ ω, f ω ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem theorem_A_cauchy_schwarz_proof {Ω : Type*} [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.SigmaFinite ν] (hνμ : ν ≪ μ) (υ C : ℝ≥0∞)
    (hmass : υ / 2 ≤ ν Set.univ) (hsq : ∫⁻ ω, (ν.rnDeriv μ ω) ^ 2 ∂μ ≤ C) :
    υ ^ 2 / (4 * C) ≤ μ Set.univ := by
  have hν : ν Set.univ ^ 2 ≤ μ Set.univ * C := by
    rw [← Measure.lintegral_rnDeriv hνμ]
    exact (h5_sq_lintegral_le μ (Measure.measurable_rnDeriv ν μ).aemeasurable).trans
      (mul_le_mul_right hsq _)
  have hυ : υ ≤ 2 * ν Set.univ := by
    rwa [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num), mul_comm] at hmass
  apply ENNReal.div_le_of_le_mul
  calc υ ^ 2 ≤ (2 * ν Set.univ) ^ 2 := by gcongr
    _ = 4 * ν Set.univ ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ 4 * (μ Set.univ * C) := by gcongr
    _ = μ Set.univ * (4 * C) := by ring

end BoseHubbard
