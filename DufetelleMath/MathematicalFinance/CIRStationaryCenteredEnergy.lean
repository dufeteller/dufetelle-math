import Foundations.Probability.GammaHardy
import LSV.CenteredRawFisherCoercivity

/-! The centered price dissipation at the stationary CIR factor. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Probability

/-- The centered CIR price direction controls the raw weighted energy
with the coefficient ((ν-1)/ν), determined by the exact inverse
moment of the stationary gamma factor. -/
theorem cirStationary_centered_price_energy {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (f : ℝ → ℝ) (hf : MemLp f 2 (gammaMeasure ν rate))
    (hF : (∫ y, f y ∂gammaMeasure ν rate) = 0) :
    let μ := gammaMeasure ν rate
    let m := fun y => rate*y/ν
    let k := ∫ y, m y*f y ∂μ
    Integrable (fun y => m y*(f y-k)^2) μ →
    Integrable (fun y => m y*(f y)^2) μ ∧
      ((ν-1)/ν)*(∫ y, m y*(f y)^2 ∂μ) ≤ ∫ y, m y*(f y-k)^2 ∂μ := by
  intro μ m k hE
  have hν₀ : 0 < ν := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hmPos : ∀ᵐ y ∂μ, 0 < m y := by
    apply Filter.Eventually.mono (p := fun y : ℝ => 0 < y) _
      (fun y hy => div_pos (mul_pos hr hy) hν₀)
    rw [ae_iff]
    simp only [not_lt]
    change (gammaMeasure ν rate) (Iic 0) = 0
    rw [gammaMeasure,withDensity_apply _ measurableSet_Iic]
    calc
      _ = ∫⁻ _ : ℝ in Iic 0, (0:ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Iic (fun y hy => by
          rcases lt_or_eq_of_le (show y ≤ 0 from hy) with hn | he
          · exact gammaPDF_of_neg hn
          · subst y
            rw [gammaPDF_of_nonneg le_rfl,Real.zero_rpow (show ν-1 ≠ 0 by linarith),mul_zero,
              zero_mul,ENNReal.ofReal_zero])
      _ = _ := by simp
  have hM : MemLp m 2 μ := by
    have i₂ : Integrable (fun y : ℝ => y^2) μ := by
      simpa only [Real.rpow_two] using
        (integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := 2) hν₀ hr (by positivity))
    have hi : MemLp id 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr i₂
    have he : m = fun y => (rate/ν)*y := funext (fun y => by dsimp only [m]; ring)
    rw [he]
    exact hi.const_mul _
  have hInv : Integrable (fun y => (m y)⁻¹) μ := by
    have h := integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := -1) hν₀ hr (by linarith)
    rw [show (fun y => (m y)⁻¹) = fun y => (ν/rate)*y⁻¹ from by
      funext y
      dsimp only [m]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring]
    exact (by simpa only [Real.rpow_neg_one] using h.const_mul (ν/rate))
  obtain ⟨hMean,_,hI⟩ := gammaMeasure_normalizedFactor_moments hν hr
  have h := LSV.centered_raw_fisher_bound m f hmPos (hM.integrable (by norm_num)) hInv
    (hf.integrable (by norm_num)) (hM.integrable_mul hf) hMean hF hE
  refine ⟨h.1,?_⟩
  have hB := h.2
  change _ ≤ (∫ y, (m y)⁻¹ ∂gammaMeasure ν rate)*_ at hB
  rw [hI] at hB
  let X := ∫ y, m y*(f y)^2 ∂μ
  let Y := ∫ y, m y*(f y-k)^2 ∂μ
  change X ≤ (ν/(ν-1))*Y at hB
  change ((ν-1)/ν)*X ≤ Y
  apply le_of_mul_le_mul_left ?_ (show 0 < ν from hν₀)
  have hp : 0 < ν-1 := by linarith
  have h := mul_le_mul_of_nonneg_left hB hp.le
  calc
    _ = (ν-1)*X := by field_simp
    _ ≤ (ν-1)*(ν/(ν-1)*Y) := h
    _ = _ := by field_simp [hp.ne']

end DufetelleMath.MathematicalFinance
