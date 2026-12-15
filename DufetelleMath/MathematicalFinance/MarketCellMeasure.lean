import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The reference Stieltjes price measure identifies a grid quote shock with
the corresponding weighted cell average. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Relative premium changes at two dates are weighted averages of the
relative price-measure density. The weight is the actual reference premium
increment across that cell. -/
theorem relativePremiumIncrement_eq_priceMeasureAverage
    (p ref : StieltjesFunction ℝ) (y : ℝ → ℝ) {s t : ℝ}
    (hst : s ≤ t) (href : ref s < ref t)
    (hDensity : p.measure = ref.measure.withDensity (fun u => ENNReal.ofReal (1+y u)))
    (hy : IntegrableOn y (Ioc s t) ref.measure)
    (hyPos : ∀ᵐ u ∂ref.measure.restrict (Ioc s t), 0 ≤ 1+y u) :
    ((p t-p s)-(ref t-ref s))/(ref t-ref s) =
      (∫ u in Ioc s t, y u ∂ref.measure)/(ref t-ref s) := by
  have hRef : 0 < ref t-ref s := sub_pos.mpr href
  have hFinite : ref.measure (Ioc s t) < ∞ := by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top
  have hOne : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc s t) ref.measure :=
    integrableOn_const hFinite.ne
  have hY : IntegrableOn (fun u => 1+y u) (Ioc s t) ref.measure := hOne.add hy
  have hMeas := p.measure_Ioc s t
  rw [hDensity,withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hY hyPos] at hMeas
  have hInt : 0 ≤ ∫ u in Ioc s t, (1+y u) ∂ref.measure := integral_nonneg_of_ae hyPos
  have hEq : (∫ u in Ioc s t, (1+y u) ∂ref.measure) = p t-p s := by
    exact (ENNReal.ofReal_eq_ofReal_iff hInt (sub_nonneg.mpr (p.mono' hst))).mp hMeas
  rw [integral_add hOne hy,integral_const, Measure.real,Measure.restrict_apply_univ,smul_eq_mul,
    mul_one,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal hRef.le] at hEq
  rw [← hEq,add_sub_cancel_left]

/-- Cell means reproduce continuous price-rate data uniformly whenever the
cell diameter is below its modulus of continuity. The estimate uses its
reference mass and is independent of the neighboring cell sizes. -/
theorem abs_priceMeasureAverage_sub_le (ref : StieltjesFunction ℝ)
    (f : ℝ → ℝ) {s t x ε : ℝ} (href : ref s < ref t)
    (hf : IntegrableOn f (Ioc s t) ref.measure)
    (hε : ∀ u ∈ Ioc s t, |f u-f x| ≤ ε) :
    |(∫ u in Ioc s t, f u ∂ref.measure)/(ref t-ref s)-f x| ≤ ε := by
  let μ := ref.measure.restrict (Ioc s t)
  let m := ref t-ref s
  have hm : 0 < m := sub_pos.mpr href
  have hMass : μ.real univ = m := by
    rw [Measure.real,Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal hm.le]
  have hFinite : μ univ < ∞ := by
    rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure μ := ⟨hFinite⟩
  have hConst (c : ℝ) : Integrable (fun _ : ℝ => c) μ := integrable_const c
  have hMain : |∫ u, f u-f x ∂μ| ≤ m*ε := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun u => ‖f u-f x‖) μ := (hf.sub (hConst _)).norm
    have hr : ∀ᵐ u ∂μ, ‖f u-f x‖ ≤ ε := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hε u hu
    exact (integral_mono_ae hi (hConst _) hr).trans_eq (by rw [integral_const,hMass,smul_eq_mul])
  change |(∫ u, f u ∂μ)/m-f x| ≤ ε
  rw [div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm]
  rw [integral_sub hf (hConst _),integral_const,hMass,smul_eq_mul] at hMain
  simpa only [mul_comm] using hMain

end DufetelleMath.MathematicalFinance
