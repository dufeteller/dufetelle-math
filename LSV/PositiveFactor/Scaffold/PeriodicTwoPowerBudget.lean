/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveSignedMoments
import LSV.PositiveFactor.Scaffold.PrimitivePowerEnvelope

/-! use the centered support, rather than global bounds on periodic coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem positive_centered_support_of_nonzero
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (initial : ProbabilityMeasure (ℝ×ℝ))
    (k : ℕ) (w : ℝ × (ℝ × ℝ))
    (hw : d.periodicEntropyFamilyDensity hT 1
      (by norm_num) initial k w ≠ 0) :
    |w.2.1| ≤ driftTorusRadius k ∧ |w.2.2| ≤ driftTorusRadius k := by
  let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
  let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
  change (F.systems k).centeredDensity (F.limit k) w ≠ 0 at hw
  unfold ClassicalSelectedFiniteDensitySequence.centeredDensity at hw
  have hc : (w.2.1+g.initial.Lx/2,w.2.2+g.initial.Ly/2) ∈
      Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := by
    by_contra hb
    exact hw (indicator_of_notMem hb _)
  have heX : g.initial.Lx = 2*driftTorusRadius k := rfl
  have heY : g.initial.Ly = 2*driftTorusRadius k := rfl
  rcases hc with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rw [heX] at hx₀ hx₁
  rw [heY] at hy₀ hy₁
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩


theorem positive_periodic_two_power_budget
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (initial : ProbabilityMeasure (ℝ×ℝ))
    (k : ℕ) (r s C U N : ℝ) (hC : 0 ≤ C)
    (f : CoefficientSpace → ℝ) (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
    (hbound : ∀ w : CoefficientSpace, |w.2.1| ≤ driftTorusRadius k →
      |w.2.2| ≤ driftTorusRadius k → f w ≤ C*(Real.exp (r*w.2.2)+Real.exp (s*w.2.2)))
    (hr : let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => Real.exp (r*z.2)*p (t,z)) volume ∧
        (∫ z,Real.exp (r*z.2)*p (t,z) ∂volume) ≤ U)
    (hs : let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => Real.exp (s*z.2)*p (t,z)) volume ∧
        (∫ z,Real.exp (s*z.2)*p (t,z) ∂volume) ≤ N) :
    let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
    ∀ᵐ t ∂compactTimeMeasure d.T,
      Integrable (fun z => f (t,z)*p (t,z)) volume ∧
      (∫ z,f (t,z)*p (t,z) ∂volume) ≤ C*(U+N) := by
  intro p
  let S := (d.periodicEntropyFamily hT 1 (by norm_num) initial).systems k
  let L := (d.periodicEntropyFamily hT 1 (by norm_num) initial).limit k
  have hp0 := Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative hT 1
    (by norm_num) initial k)
  filter_upwards [hp0,hr,hs] with t hp₀ hR hS
  have hpm : Measurable (fun z : ℝ×ℝ => p (t,z)) :=
    (S.centeredDensity_measurable L).comp (measurable_const.prodMk measurable_id)
  let W := fun z : ℝ×ℝ => C*(Real.exp (r*z.2)*p (t,z)+Real.exp (s*z.2)*p (t,z))
  have hDom : ∀ᵐ z ∂(volume : Measure (ℝ×ℝ)), f (t,z)*p (t,z) ≤ W z := by
    filter_upwards [hp₀] with z hz
    by_cases hz₀ : p (t,z)=0
    · simp [W,hz₀]
    · have hmem := positive_centered_support_of_nonzero d hT initial k (t,z) hz₀
      calc
        _ ≤ C*(Real.exp (r*z.2)+Real.exp (s*z.2))*p (t,z) :=
          mul_le_mul_of_nonneg_right (hbound (t,z) hmem.1 hmem.2) hz
        _ = W z := by dsimp [W]; ring
  have hDi : Integrable W volume := (hR.1.add hS.1).const_mul C
  have hI : Integrable (fun z => f (t,z)*p (t,z)) volume := by
    apply hDi.mono' (((hf.comp (measurable_const.prodMk measurable_id)).mul hpm).aestronglyMeasurable)
    filter_upwards [hp₀,hDom] with z hz hb
    change ‖f (t,z) * p (t,z)‖ ≤ W z
    have hn : 0 ≤ f (t,z) * p (t,z) := mul_nonneg (hf0 (t,z)) hz
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb
  refine ⟨hI,(integral_mono_ae hI hDi hDom).trans ?_⟩
  dsimp only [W]
  rw [integral_const_mul,integral_add hR.1 hS.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hR.2 hS.2) hC

end
end LSV.PositiveFactor.Scaffold
