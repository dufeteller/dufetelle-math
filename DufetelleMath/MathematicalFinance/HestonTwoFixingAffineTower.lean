import DufetelleMath.MathematicalFinance.HestonAffineCharacteristicStopped
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Combining the two cell affine transforms at the first fixing. -/

open Complex Filter MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The two-cell characteristic expectation follows by pulling out the
first fixing and using the first cell at frequency `u+v`, with terminal
Riccati coefficient given by the second cell. -/
theorem integral_hestonTwoFixing_of_conditionalAffine
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₀ m₁ : MeasurableSpace Ω} (hm₀ : m₀ ≤ m) (hm₁ : m₁ ≤ m)
    (X₀ Y₀ X₁ Y₁ X₂ Y₂ : Ω → ℝ)
    (hX₁ : StronglyMeasurable[m₁] X₁)
    (hX₂ : @Measurable Ω ℝ m _ X₂) (hY₂ : @Measurable Ω ℝ m _ Y₂)
    (hP₂ : ∀ᵐ w ∂μ, 0 ≤ Y₂ w)
    (u v : ℝ) (A₁ B₁ A₂ B₂ Z : ℂ) (hZ : Z.re ≤ 0) :
    let F (w : Ω) := Complex.exp (I*(u : ℂ)*(X₁ w : ℂ))
    let G (w : Ω) := Complex.exp (I*(v : ℂ)*(X₂ w : ℂ)+Z*(Y₂ w : ℂ))
    let P (w : Ω) := Complex.exp (I*(v : ℂ)*(X₁ w : ℂ)+A₂+B₂*(Y₁ w : ℂ))
    let G₁ (w : Ω) := Complex.exp (I*((u+v : ℝ) : ℂ)*(X₁ w : ℂ)+B₂*(Y₁ w : ℂ))
    let P₀ (w : Ω) := Complex.exp (I*((u+v : ℝ) : ℂ)*(X₀ w : ℂ)+A₁+B₁*(Y₀ w : ℂ))
    μ[G | m₁] =ᵐ[μ] P → μ[G₁ | m₀] =ᵐ[μ] P₀ →
    (∫ w, F w*G w ∂μ) = Complex.exp A₂*(∫ w, P₀ w ∂μ) := by
  intro F G P G₁ P₀ hLast hFirst
  have hF : StronglyMeasurable[m₁] F := Complex.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable hX₁))
  have hFB (w : Ω) : ‖F w‖ ≤ 1 := by
    change ‖Complex.exp (I*(u : ℂ)*(X₁ w : ℂ))‖ ≤ 1
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [Complex.mul_re,Complex.mul_im]
  have hGm : @Measurable Ω ℂ m _ G := by
    dsimp only [G]
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hX₂)).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hY₂)))
  have hGi : Integrable G μ := (integrable_const (1 : ℝ)).mono' hGm.aestronglyMeasurable (by
    filter_upwards [hP₂] with w hw
    simpa only [zero_re,add_zero] using norm_hestonAffineCharacteristicTest_le_one
      (a := 0) (b := Z) hw (by simp) hZ v (X₂ w))
  have hPull : μ[(fun w => F w*G w) | m₁] =ᵐ[μ] fun w => F w*μ[G | m₁] w :=
    condExp_aestronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hm₁
      hF.aestronglyMeasurable hGi 1 (ae_of_all _ hFB)
  have hTower₂ : (∫ w, F w*G w ∂μ) = ∫ w, F w*P w ∂μ := by
    refine (integral_condExp (f := fun w => F w*G w) hm₁).symm.trans (integral_congr_ae ?_)
    exact hPull.trans (hLast.mono (fun w hw => congrArg (F w*·) hw))
  have hPhase (w : Ω) : F w*P w = Complex.exp A₂*G₁ w := by
    dsimp only [F,P,G₁]
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hTower₁ : (∫ w, G₁ w ∂μ) = ∫ w, P₀ w ∂μ :=
    (integral_condExp (f := G₁) hm₀).symm.trans (integral_congr_ae hFirst)
  calc
    _ = ∫ w, F w*P w ∂μ := hTower₂
    _ = ∫ w, Complex.exp A₂*G₁ w ∂μ := integral_congr_ae (ae_of_all _ hPhase)
    _ = Complex.exp A₂*(∫ w, G₁ w ∂μ) := integral_const_mul _ _
    _ = _ := congrArg (Complex.exp A₂*·) hTower₁

end DufetelleMath.MathematicalFinance
