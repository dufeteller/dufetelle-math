import Foundations.Analysis.FejerTensorFiniteFourierPrice
import Foundations.Analysis.FourierIncrementTail

/-! Fourier characteristic expectations in fixing and increment coordinates. -/

open AddCircle MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The nontriangular fixing spectrum becomes `(n+m,m)` after expressing
the second fixing as the first fixing plus its next increment. -/
theorem addCircleTensorFourier_fixings_eq_increments {T : ℝ} (n : ℤ × ℤ) (x y : ℝ) :
    addCircleTensorFourier n ((x : AddCircle T),((x+y : ℝ) : AddCircle T)) =
      addCircleTensorFourier (twoFixingIncrementFrequencies n) ((x : AddCircle T),(y : AddCircle T)) := by
  simp only [addCircleTensorFourier,twoFixingIncrementFrequencies,Equiv.coe_fn_mk,fourier_coe_apply,← Complex.exp_add]
  simp only [div_eq_mul_inv]
  congr 1
  push_cast
  ring

/-- Under wrapping, the joint characteristic expectation of the fixing
variables is the corresponding two-increment expectation. -/
theorem integral_addCircleTensorFourier_fixingLaw_eq_increments {T : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (n : ℤ × ℤ) :
    let F (w : Ω) : AddCircle T × AddCircle T := ((X w : AddCircle T),((X w+Y w : ℝ) : AddCircle T))
    (∫ u, addCircleTensorFourier n u ∂μ.map F) =
      ∫ w, addCircleTensorFourier (twoFixingIncrementFrequencies n)
        ((X w : AddCircle T),(Y w : AddCircle T)) ∂μ := by
  intro F
  have hCont : Continuous (fun x : ℝ => (x : AddCircle T)) := continuous_quotient_mk'
  have hC : Measurable (fun x : ℝ => (x : AddCircle T)) := hCont.measurable
  have hF : Measurable F := (hC.comp hX).prodMk (hC.comp (hX.add hY))
  rw [integral_map hF.aemeasurable (continuous_addCircleTensorFourier n).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun w => addCircleTensorFourier_fixings_eq_increments n (X w) (Y w))

end DufetelleMath.Analysis
