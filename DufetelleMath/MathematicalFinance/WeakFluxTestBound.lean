import DufetelleMath.MathematicalFinance.ExactDualFluxDefect
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A weighted weak defect estimate with explicit constants. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private theorem pointwise_markedVarianceDefect_abs_le {a b p delta d z G : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hp : |p| ≤ G) (hd : 0 ≤ 1+d) :
    |a*(p*(d-z)+delta*d) + b*(p*(Real.sqrt (1+d)-1-z/2)+delta*(Real.sqrt (1+d)-1))| ≤
      G*(3*|d-z|/2+d^2/2) + 2*(|delta| * |d|) := by
  let s := Real.sqrt (1+d)-1
  let r := Real.sqrt (1+d)-1-z/2
  have hG := (abs_nonneg p).trans hp
  have hs : |s| ≤ |d| := abs_sqrt_varianceChange_sub_one_le hd
  have hr : |r| ≤ |d-z|/2+d^2/2 := abs_sqrt_varianceChange_sub_linear_le hd
  have hLeft : |a*(p*(d-z)+delta*d)| ≤ G*|d-z|+|delta| * |d| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) le_rfl
  have hRight : |b*(p*r+delta*s)| ≤ G*(|d-z|/2+d^2/2)+|delta| * |d| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hp hr (abs_nonneg _) hG) (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  exact (abs_add_le _ _).trans ((add_le_add hLeft hRight).trans_eq (by ring))

/-- A weak flux test with bounded signs and density ratios has an integrated
error controlled by the exact quotient remainder, the square of the total
relative variance change, and the product of the two displacement norms. -/
theorem integral_markedVarianceDefect_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a b p delta d z : Ω → ℝ) (G : ℝ)
    (hBound : ∀ᵐ x ∂μ, |a x| ≤ 1 ∧ |b x| ≤ 1 ∧ |p x| ≤ G ∧ 0 ≤ 1+d x)
    (hd : MemLp d 2 μ) (hDelta : MemLp delta 2 μ) (hz : Integrable (d-z) μ)
    (hPair : Integrable (fun x => a x*(p x*(d x-z x)+delta x*d x) +
        b x*(p x*(Real.sqrt (1+d x)-1-z x/2)+delta x*(Real.sqrt (1+d x)-1))) μ) :
    |∫ x, a x*(p x*(d x-z x)+delta x*d x) +
        b x*(p x*(Real.sqrt (1+d x)-1-z x/2)+delta x*(Real.sqrt (1+d x)-1)) ∂μ| ≤
      G*(3*(∫ x, |d x-z x| ∂μ)/2+(∫ x, (d x)^2 ∂μ)/2) +
        2*(Real.sqrt (∫ x, (delta x)^2 ∂μ)*Real.sqrt (∫ x, (d x)^2 ∂μ)) := by
  let f := fun x => a x*(p x*(d x-z x)+delta x*d x) +
    b x*(p x*(Real.sqrt (1+d x)-1-z x/2)+delta x*(Real.sqrt (1+d x)-1))
  let r := fun x => |d x-z x|
  let v := fun x => (d x)^2
  let prod := fun x => |delta x| * |d x|
  have hr : Integrable r μ := hz.abs
  have hv : Integrable v μ := hd.integrable_sq
  have hp : Integrable prod μ := memLp_one_iff_integrable.mp (hDelta.abs.mul hd.abs)
  have hI : Integrable (fun x => G*(3*r x/2+v x/2)+2*prod x) μ :=
    ((((hr.const_mul 3).div_const 2).add (hv.div_const 2)).const_mul G).add (hp.const_mul 2)
  have hP : (∫ x, prod x ∂μ) ≤ Real.sqrt (∫ x, (delta x)^2 ∂μ)*Real.sqrt (∫ x, (d x)^2 ∂μ) := by
    have ha : 0 ≤ᵐ[μ] fun x => |delta x| := ae_of_all _ fun _ => abs_nonneg _
    have hb : 0 ≤ᵐ[μ] fun x => |d x| := ae_of_all _ fun _ => abs_nonneg _
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two ha hb
      (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun x => |delta x|) 2 μ from hDelta.abs))
      (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun x => |d x|) 2 μ from hd.abs))
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow, sq_abs] using h
  have hF : (∫ x, |f x| ∂μ) ≤ ∫ x, G*(3*r x/2+v x/2)+2*prod x ∂μ := by
    apply integral_mono_ae hPair.abs hI
    filter_upwards [hBound] with x hx
    exact pointwise_markedVarianceDefect_abs_le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [integral_add (f := fun x => G*(3*r x/2+v x/2)) (g := fun x => 2*prod x)
      ((((hr.const_mul 3).div_const 2).add (hv.div_const 2)).const_mul G) (hp.const_mul 2),
    integral_const_mul,integral_const_mul,
    integral_add (f := fun x => 3*r x/2) (g := fun x => v x/2) ((hr.const_mul 3).div_const 2) (hv.div_const 2),
    integral_div,integral_div,integral_const_mul] at hF
  have ha : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact (ha.trans hF).trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hP zero_le_two))

end DufetelleMath.MathematicalFinance
