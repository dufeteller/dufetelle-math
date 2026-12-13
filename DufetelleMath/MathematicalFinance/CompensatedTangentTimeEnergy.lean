import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Integrating factor estimates for the compensated product tangent energy. -/

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

/-- The weighted integrated differential inequality underlying the energy
estimate for the compensated product tangent. The source and dissipation
need only be integrable in time. -/
theorem compensatedProduct_tangentEnergy_integratingFactor {a b Λ γ σ : ℝ} (hab : a ≤ b)
    {E E' diss source : ℝ → ℝ} (hE : ContinuousOn E (Icc a b))
    (hDerivative : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hRate : IntervalIntegrable E' volume a b) (hDiss : IntervalIntegrable diss volume a b)
    (hSource : IntervalIntegrable source volume a b)
    (hEstimate : ∀ t ∈ Ioo a b, E' t+γ*diss t ≤ Λ*E t+σ*source t) :
    Real.exp (-(Λ*b))*E b + γ*(∫ t in a..b, Real.exp (-(Λ*t))*diss t) ≤
      Real.exp (-(Λ*a))*E a + σ*(∫ t in a..b, Real.exp (-(Λ*t))*source t) := by
  let w := fun t => Real.exp (-(Λ*t))
  let W := fun t => w t * E t
  have hw : Continuous w := by dsimp only [w]; fun_prop
  have hW : ContinuousOn W (Icc a b) := hw.continuousOn.mul hE
  have hwE : IntervalIntegrable E volume a b := hE.intervalIntegrable_of_Icc hab
  have hwRate : IntervalIntegrable (fun t => w t*(E' t-Λ*E t)) volume a b :=
    (hRate.sub (hwE.const_mul Λ)).continuousOn_mul hw.continuousOn
  have hwDiss : IntervalIntegrable (fun t => w t*diss t) volume a b :=
    hDiss.continuousOn_mul (hw.continuousOn)
  have hwSource : IntervalIntegrable (fun t => w t*source t) volume a b :=
    hSource.continuousOn_mul (hw.continuousOn)
  have hW' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt W (w t*(E' t-Λ*E t)) t := by
    have hLinear : HasDerivAt (fun t : ℝ => -(Λ*t)) (-Λ) t := by
      simpa only [neg_one_mul,mul_one,id_eq] using (((hasDerivAt_id t).const_mul Λ).const_mul (-1))
    have h := hLinear.exp.mul (hDerivative t ht)
    convert h using 1
    dsimp only [w]
    ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hW hW' hwRate
  have hMono := intervalIntegral.integral_mono_on_of_le_Ioo hab (hwRate.add (hwDiss.const_mul γ))
    (hwSource.const_mul σ) (fun t ht => ?_)
  · rw [intervalIntegral.integral_add (f := fun t => w t*(E' t-Λ*E t))
        (g := fun t => γ*(w t*diss t)) hwRate (hwDiss.const_mul γ),
      hInt,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hMono
    change W b + γ*(∫ t in a..b, w t*diss t) ≤ W a + σ*(∫ t in a..b, w t*source t)
    linarith only [hMono]
  · change w t*(E' t-Λ*E t)+γ*(w t*diss t) ≤ σ*(w t*source t)
    have h := mul_le_mul_of_nonneg_left (hEstimate t ht) (Real.exp_nonneg (-(Λ*t)))
    change w t*(E' t+γ*diss t) ≤ w t*(Λ*E t+σ*source t) at h
    linarith only [h, show w t*(E' t-Λ*E t)+γ*(w t*diss t) =
      w t*(E' t+γ*diss t)-w t*(Λ*E t) by ring,
      show w t*(Λ*E t+σ*source t) = w t*(Λ*E t)+σ*(w t*source t) by ring]

/-- Unweighted time estimate for the compensated product tangent. It keeps
both the endpoint energy and the integrated dissipation, with the growth
factor given by the upper bound on the scalar current correction. -/
theorem compensatedProduct_tangentEnergy_time_le {a b Λ γ σ : ℝ} (hab : a ≤ b)
    (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    {E E' diss source : ℝ → ℝ} (hE : ContinuousOn E (Icc a b))
    (hDerivative : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hRate : IntervalIntegrable E' volume a b) (hDiss : IntervalIntegrable diss volume a b)
    (hSource : IntervalIntegrable source volume a b)
    (hDiss₀ : ∀ t ∈ Icc a b, 0 ≤ diss t) (hSource₀ : ∀ t ∈ Icc a b, 0 ≤ source t)
    (hEstimate : ∀ t ∈ Ioo a b, E' t+γ*diss t ≤ Λ*E t+σ*source t) :
    E b + γ*(∫ t in a..b, diss t) ≤ Real.exp (Λ*(b-a))*(E a+σ*(∫ t in a..b, source t)) := by
  let w := fun t => Real.exp (-(Λ*t))
  have hw : Continuous w := by dsimp only [w]; fun_prop
  have hwDiss : IntervalIntegrable (fun t => w t*diss t) volume a b := hDiss.continuousOn_mul hw.continuousOn
  have hwSource : IntervalIntegrable (fun t => w t*source t) volume a b := hSource.continuousOn_mul hw.continuousOn
  have hD : w b*(∫ t in a..b, diss t) ≤ ∫ t in a..b, w t*diss t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hDiss.const_mul _) hwDiss (fun t ht => ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hΛ))) (hDiss₀ t ht)
  have hS : (∫ t in a..b, w t*source t) ≤ w a*(∫ t in a..b, source t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hwSource (hSource.const_mul _) (fun t ht => ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.1 hΛ))) (hSource₀ t ht)
  have h := compensatedProduct_tangentEnergy_integratingFactor hab hE hDerivative hRate hDiss hSource hEstimate
  have hWeighted : w b*(E b+γ*(∫ t in a..b, diss t)) ≤ w a*(E a+σ*(∫ t in a..b, source t)) := by
    rw [mul_add,mul_add,mul_left_comm (w b),mul_left_comm (w a)]
    exact ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hD hγ)).trans h).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hS hσ))
  have hRatio : w a = w b*Real.exp (Λ*(b-a)) := by
    dsimp only [w]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hRatio,mul_assoc] at hWeighted
  exact (mul_le_mul_iff_right₀ (Real.exp_pos (-(Λ*b)))).mp hWeighted

/-- Zero initial energy and zero dual source imply zero final energy for
the homogeneous tested balance. -/
theorem compensatedProduct_tangentEnergy_time_zero {a b Λ γ : ℝ} (hab : a ≤ b)
    (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ) {E E' diss : ℝ → ℝ} (hE : ContinuousOn E (Icc a b))
    (hInitial : E a = 0) (hFinal₀ : 0 ≤ E b)
    (hDerivative : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hRate : IntervalIntegrable E' volume a b) (hDiss : IntervalIntegrable diss volume a b)
    (hDiss₀ : ∀ t ∈ Icc a b, 0 ≤ diss t) (hEstimate : ∀ t ∈ Ioo a b, E' t+γ*diss t ≤ Λ*E t) :
    E b = 0 := by
  have h := compensatedProduct_tangentEnergy_time_le (σ := 0) (source := fun _ => 0) hab hΛ hγ
    le_rfl hE hDerivative hRate hDiss (intervalIntegrable_const (c := (0:ℝ))) hDiss₀
    (fun _ _ => le_rfl) (by simpa only [mul_zero,add_zero] using hEstimate)
  rw [hInitial,zero_mul,add_zero,mul_zero] at h
  exact le_antisymm ((le_add_of_nonneg_right
    (mul_nonneg hγ (intervalIntegral.integral_nonneg hab hDiss₀))).trans h) hFinal₀

end DufetelleMath.MathematicalFinance
