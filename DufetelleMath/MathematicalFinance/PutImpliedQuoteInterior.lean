import DufetelleMath.MathematicalFinance.SemiStaticHedge
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A strictly interior put price for a positive martingale spot
with mass on both sides of the strike. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A put on a strictly positive integrable spot with probability
mass on both sides of the strike is strictly between intrinsic
value and the strike. The spot's mean is the forward. -/
theorem putPrice_mem_Ioo_of_two_sided_spot {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → ℝ}
    (hS : Integrable S μ) (hPos : ∀ᵐ ω ∂μ, 0 < S ω)
    {K F : ℝ} (hK : 0 < K) (hF : (∫ ω, S ω ∂μ) = F)
    (hBelow : 0 < μ {ω | S ω < K}) (hAbove : 0 < μ {ω | K < S ω}) :
    (∫ ω, putPayoff K (S ω) ∂μ) ∈ Ioo (putPayoff K F) K := by
  let p := fun ω => putPayoff K (S ω)
  let c := fun ω => putPayoff (S ω) K
  have hp : Integrable p μ := integrable_putPayoff hS K
  have hc : Integrable c μ := by
    have h := integrable_putPayoff hS.neg (-K)
    convert h using 1
    funext ω
    show max (S ω-K) 0 = max (-K- -S ω) 0
    congr 1
    ring
  have hp₀ : 0 < (∫ ω, p ω ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _) hp).2
    convert hBelow using 2
    ext ω
    simp [Function.mem_support,not_le]
  have hc₀ : 0 < (∫ ω, c ω ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _) hc).2
    convert hAbove using 2
    ext ω
    simp [Function.mem_support,not_le]
  have hParity (ω : Ω) : p ω-c ω = K-S ω := by
    dsimp only [p,c,putPayoff]
    by_cases h : S ω ≤ K
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]
      ring
  have hPriceParity : (∫ ω, p ω ∂μ)-(∫ ω, c ω ∂μ) = K-F := by
    rw [← integral_sub hp hc]
    simp_rw [hParity]
    rw [integral_sub (integrable_const _) hS,integral_const,hF]
    simp
  have hGap : 0 < ∫ ω, K-p ω ∂μ := by
    have hpLt : ∀ᵐ ω ∂μ, 0 < K-p ω := by
      filter_upwards [hPos] with ω hω
      exact sub_pos.mpr (max_lt (sub_lt_self _ hω) hK)
    apply (integral_pos_iff_support_of_nonneg_ae (hpLt.mono fun _ h => h.le)
      ((integrable_const K).sub hp)).2
    have he : Function.support (fun ω => K-p ω) =ᵐ[μ] univ :=
      hpLt.mono fun _ hw => by simp [hw.ne']
    rw [measure_congr he,measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const _) hp,integral_const] at hGap
  simp only [probReal_univ,one_smul] at hGap
  exact ⟨max_lt (by linarith only [hc₀,hPriceParity]) hp₀,by linarith only [hGap]⟩

end DufetelleMath.MathematicalFinance
