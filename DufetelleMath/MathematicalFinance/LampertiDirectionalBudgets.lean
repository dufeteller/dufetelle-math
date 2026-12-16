import Foundations.Analysis.DampedVolterraIntegratedSource
import DufetelleMath.MathematicalFinance.VarianceClockCoupling

/-! Calendar energy bounds for Lamperti height and mixed responses. -/

open MeasureTheory Set
open scoped Interval ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Cauchy--Schwarz on a calendar prefix followed by monotonicity of
the two squared integrals. -/
private theorem integral_clock_mul_abs_prefix_le {f V : ℝ → ℝ} (hf : Continuous f) (hV : Continuous V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ r in (0 : ℝ)..s, |f r| * |V r|) ≤
      Real.sqrt (∫ r in (0 : ℝ)..t,(f r)^2)*Real.sqrt (∫ r in (0 : ℝ)..t,(V r)^2) := by
  apply (integral_clock_mul_abs_le hf hV hs).trans
  have hMono {g : ℝ → ℝ} (hg : Continuous g) :
      (∫ r in (0 : ℝ)..s,(g r)^2) ≤ ∫ r in (0 : ℝ)..t,(g r)^2 := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg.pow 2).intervalIntegrable 0 s) ((hg.pow 2).intervalIntegrable s t)
    simp only [Pi.pow_apply] at he
    have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst (fun r => sq_nonneg (g r))
    linarith only [he,h₀]
  exact mul_le_mul (Real.sqrt_le_sqrt (hMono hf)) (Real.sqrt_le_sqrt (hMono hV))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The first height variation contributes linearly in the calendar
L² norm through the drift, with the additive noise budget kept explicit. -/
theorem abs_varianceClock_height_response_le
    {u k V a a' X J P : ℝ → ℝ}
    (hu : Continuous u) (hk : Continuous k) (hV : Continuous V)
    (ha : Continuous a) (ha' : Continuous a') (hX : Continuous X) (hJ : Continuous J)
    (hP : Continuous P) (hSign : ∀ z, 0 ≤ a' z) (hV₀ : ∀ s, 0 ≤ V s)
    {T U B N : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (huB : ∀ s ∈ Icc 0 T, |u s| ≤ U) (haB : ∀ z, |a z| ≤ B)
    (hNoise : ∀ s ∈ Icc 0 T, |J s| ≤ N)
    (hEq : ∀ s ∈ Icc 0 T, P s = J s-∫ r in (0 : ℝ)..s,
      (u r)^2*V r*a' (X r)*P r+2*u r*k r*V r*a (X r)) :
    ∀ s ∈ Icc 0 T, |P s| ≤ 2*(N+2*U*B*
      (Real.sqrt (∫ r in (0 : ℝ)..T,(k r)^2)*Real.sqrt (∫ r in (0 : ℝ)..T,(V r)^2))) := by
  let A := fun r => (u r)^2*V r*a' (X r)
  let b := fun r => 2*u r*k r*V r*a (X r)
  have hA : Continuous A := ((hu.pow 2).mul hV).mul (ha'.comp hX)
  have hb : Continuous b := (((continuous_const.mul hu).mul hk).mul hV).mul (ha.comp hX)
  let J₀ := fun s => J s-∫ r in (0 : ℝ)..s,b r
  have hJ₀ : Continuous J₀ :=
    hJ.sub (intervalIntegral.continuous_primitive (fun a b => hb.intervalIntegrable a b) 0)
  have hEq' (s : ℝ) (hs : s ∈ Icc 0 T) :
      P s = J₀ s-∫ r in (0 : ℝ)..s,A r*P r := by
    rw [hEq s hs]
    change J s-(∫ r in (0 : ℝ)..s,(A*P) r+b r) = _
    rw [intervalIntegral.integral_add ((hA.mul hP).intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
    simp only [J₀,Pi.mul_apply]
    ring
  have hI (s : ℝ) (hs : s ∈ Icc 0 T) :
      |∫ r in (0 : ℝ)..s,b r| ≤ 2*U*B*
      (Real.sqrt (∫ r in (0 : ℝ)..T,(k r)^2)*Real.sqrt (∫ r in (0 : ℝ)..T,(V r)^2)) := by
    let W := fun r => |k r| * |V r|
    have hW : Continuous W := hk.abs.mul hV.abs
    have hPt (r : ℝ) (hr : r ∈ Icc 0 s) : |b r| ≤ 2*U*B*W r := by
      have H := mul_le_mul (huB r ⟨hr.1,hr.2.trans hs.2⟩) (haB (X r)) (abs_nonneg _) hU
      simp only [b,abs_mul,show |(2 : ℝ)| = 2 by norm_num,W]
      calc
        _ = 2*(|u r| * |a (X r)|)*(|k r| * |V r|) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    calc
      _ ≤ ∫ r in (0 : ℝ)..s,|b r| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ r in (0 : ℝ)..s,2*U*B*W r := intervalIntegral.integral_mono_on hs.1
        (hb.abs.intervalIntegrable _ _) ((continuous_const.mul hW).intervalIntegrable _ _) hPt
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_clock_mul_abs_prefix_le hk hV hs.1 hs.2) (by positivity)
  intro s hs
  refine Analysis.abs_dampedVolterra_response_le_on hA hJ₀ hP hs.1
    (fun r hr => hEq' r ⟨hr.1,hr.2.trans hs.2⟩)
    (fun r _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hV₀ r)) (hSign _)) (fun r hr => ?_)
  exact (abs_sub _ _).trans (add_le_add (hNoise r ⟨hr.1,hr.2.trans hs.2⟩)
    (hI r ⟨hr.1,hr.2.trans hs.2⟩))

/-- A combined Gaussian and height derivative has a finite-variation
forcing. The terms containing the direction use calendar L², while the
remaining product uses the first height variation budget. -/
theorem abs_varianceClock_reserved_height_mixed_response_le
    {u k q V a' a'' X P G Y : ℝ → ℝ}
    (hu : Continuous u) (hk : Continuous k) (hq : Continuous q) (hV : Continuous V)
    (ha' : Continuous a') (ha'' : Continuous a'') (hX : Continuous X)
    (hP : Continuous P) (hG : Continuous G) (hY : Continuous Y)
    (hSign : ∀ z, 0 ≤ a' z) (hV₀ : ∀ s, 0 ≤ V s)
    {T U L K C R S : ℝ} (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (huB : ∀ s ∈ Icc 0 T, |u s| ≤ U) (ha'B : ∀ z, |a' z| ≤ L) (ha''B : ∀ z, |a'' z| ≤ K)
    (hPB : ∀ s ∈ Icc 0 T, |P s| ≤ R) (hGB : ∀ s ∈ Icc 0 T, |G s| ≤ S)
    (hEq : ∀ s ∈ Icc 0 T, Y s =
      (∫ r in (0 : ℝ)..s, C*k r*q r-V r*(2*u r*k r*a' (X r)*G r+(u r)^2*a'' (X r)*P r*G r))-
      ∫ r in (0 : ℝ)..s,(u r)^2*V r*a' (X r)*Y r) :
    ∀ s ∈ Icc 0 T, |Y s| ≤
      (C*Real.sqrt (∫ r in (0 : ℝ)..T,(q r)^2)+2*U*L*S*Real.sqrt (∫ r in (0 : ℝ)..T,(V r)^2))*
        Real.sqrt (∫ r in (0 : ℝ)..T,(k r)^2) +
      U^2*K*R*S*(∫ r in (0 : ℝ)..T,V r) := by
  let A := fun r => (u r)^2*V r*a' (X r)
  let b := fun r => C*k r*q r-V r*(2*u r*k r*a' (X r)*G r+(u r)^2*a'' (X r)*P r*G r)
  have hA : Continuous A := ((hu.pow 2).mul hV).mul (ha'.comp hX)
  have hb : Continuous b := ((continuous_const.mul hk).mul hq).sub (hV.mul
    (((((continuous_const.mul hu).mul hk).mul (ha'.comp hX)).mul hG).add
      ((((hu.pow 2).mul (ha''.comp hX)).mul hP).mul hG)))
  let g₁ := fun r => C*(|k r| * |q r|)
  let g₂ := fun r => (2*U*L*S)*(|k r| * |V r|)
  let g₃ := fun r => (U^2*K*R*S)*V r
  have hg₁ : Continuous g₁ := continuous_const.mul (hk.abs.mul hq.abs)
  have hg₂ : Continuous g₂ := continuous_const.mul (hk.abs.mul hV.abs)
  have hg₃ : Continuous g₃ := continuous_const.mul hV
  have hB (r : ℝ) (hr : r ∈ Icc 0 T) : |b r| ≤ g₁ r+g₂ r+g₃ r := by
    have hU₂ := pow_le_pow_left₀ (abs_nonneg _) (huB r hr) 2
    rw [sq_abs] at hU₂
    dsimp only [b]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg hC,abs_of_nonneg (hV₀ r)]
    have he : V r* |2*u r*k r*a' (X r)*G r+(u r)^2*a'' (X r)*P r*G r| ≤
        V r*(|2*u r*k r*a' (X r)*G r|+|(u r)^2*a'' (X r)*P r*G r|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (hV₀ r)
    have h₂ : V r* |2*u r*k r*a' (X r)*G r| ≤ g₂ r := by
      simp only [g₂,abs_mul,show |(2 : ℝ)| = 2 by norm_num,abs_of_nonneg (hV₀ r)]
      calc
        _ = 2*(|u r| * |a' (X r)| * |G r|)*(|k r| * V r) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul (huB r hr) (ha'B (X r)) (abs_nonneg _) hU)
              (hGB r hr) (abs_nonneg _) (mul_nonneg hU hL)) (by norm_num))
          (mul_nonneg (abs_nonneg _) (hV₀ r))).trans_eq (by ring)
    have h₃ : V r* |(u r)^2*a'' (X r)*P r*G r| ≤ g₃ r := by
      simp only [g₃,abs_mul,abs_of_nonneg (sq_nonneg (u r))]
      calc
        _ = ((u r)^2* |a'' (X r)| * |P r| * |G r|)*V r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul hU₂ (ha''B (X r)) (abs_nonneg _) (sq_nonneg U))
            (hPB r hr) (abs_nonneg _) (mul_nonneg (sq_nonneg U) hK))
            (hGB r hr) (abs_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg U) hK) hR)) (hV₀ r)
    rw [mul_add] at he
    dsimp only [g₁]
    linarith only [he,h₂,h₃]
  intro s hs
  calc
    _ ≤ ∫ r in (0 : ℝ)..s,|b r| := Analysis.abs_dampedVolterra_response_le_integral_abs_source hA hb hY hs.1
      (fun r _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hV₀ r)) (hSign _))
      (fun r hr => hEq r ⟨hr.1,hr.2.trans hs.2⟩)
    _ ≤ ∫ r in (0 : ℝ)..s,g₁ r+g₂ r+g₃ r := intervalIntegral.integral_mono_on hs.1
      (hb.abs.intervalIntegrable _ _) (((hg₁.add hg₂).add hg₃).intervalIntegrable _ _)
      (fun r hr => hB r ⟨hr.1,hr.2.trans hs.2⟩)
    _ ≤ _ := by
      have h12 : IntervalIntegrable (fun r => g₁ r+g₂ r) volume 0 s :=
        (hg₁.add hg₂).intervalIntegrable _ _
      have e₁ := intervalIntegral.integral_add h12 (hg₃.intervalIntegrable 0 s)
      have e₂ := intervalIntegral.integral_add (hg₁.intervalIntegrable (μ := volume) 0 s)
        (hg₂.intervalIntegrable 0 s)
      rw [e₁,e₂]
      simp only [g₁,g₂,g₃,intervalIntegral.integral_const_mul]
      have h₁ := mul_le_mul_of_nonneg_left (integral_clock_mul_abs_prefix_le hk hq hs.1 hs.2) hC
      have h₂ := mul_le_mul_of_nonneg_left (integral_clock_mul_abs_prefix_le hk hV hs.1 hs.2)
        (show 0 ≤ 2*U*L*S by positivity)
      have h₃ : (∫ r in (0 : ℝ)..s,V r) ≤ ∫ r in (0 : ℝ)..T,V r := by
        have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hV.intervalIntegrable 0 s) (hV.intervalIntegrable s T)
        have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2 hV₀
        linarith only [h,h₀]
      have H := add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ U^2*K*R*S))
      exact H.trans_eq (by ring)

/-- A common envelope for the height response and its Gaussian
derivative. Its direction-dependent size is the additive noise bound
plus the calendar L² norm of the direction. -/
theorem abs_varianceClock_height_jet_le_of_directional_budget
    {T U B L K C S N : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hS : 0 ≤ S) (hN : 0 ≤ N)
    (k q V P Y : ℝ → ℝ) (hV : ∀ s, 0 ≤ V s) :
    let κ := Real.sqrt (∫ r in (0 : ℝ)..T,(k r)^2)
    let Q₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(q r)^2)
    let V₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(V r)^2)
    let V₁ := ∫ r in (0 : ℝ)..T,V r
    let R := 2*(N+2*U*B*(κ*V₂))
    (∀ s ∈ Icc 0 T, |P s| ≤ R) →
    (∀ s ∈ Icc 0 T, |Y s| ≤ (C*Q₂+2*U*L*S*V₂)*κ+U^2*K*R*S*V₁) →
    let d := N+κ
    let Pbudget := 2+4*U*B*V₂
    let Ybudget := C*Q₂+2*U*L*S*V₂+U^2*K*Pbudget*S*V₁
    ∀ s ∈ Icc 0 T, |P s| ≤ Pbudget*d ∧ |Y s| ≤ Ybudget*d := by
  intro κ Q₂ V₂ V₁ R hPB hYB d Pbudget Ybudget s hs
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hQ₂ : 0 ≤ Q₂ := Real.sqrt_nonneg _
  have hV₂ : 0 ≤ V₂ := Real.sqrt_nonneg _
  have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg_of_forall hT hV
  have hNd : N ≤ d := le_add_of_nonneg_right hκ
  have hκd : κ ≤ d := le_add_of_nonneg_left hN
  have hPR : R ≤ Pbudget*d := by
    dsimp only [R,Pbudget]
    have he : 2*U*B*(κ*V₂) ≤ (2*U*B*V₂)*d := by
      rw [show 2*U*B*(κ*V₂) = (2*U*B*V₂)*κ by ring]
      exact mul_le_mul_of_nonneg_left hκd (by positivity)
    linarith only [he,hNd]
  refine ⟨(hPB s hs).trans hPR,(hYB s hs).trans ?_⟩
  have hFirst := mul_le_mul_of_nonneg_left hκd (show 0 ≤ C*Q₂+2*U*L*S*V₂ by positivity)
  have hSecond : U^2*K*R*S*V₁ ≤ (U^2*K*Pbudget*S*V₁)*d := by
    rw [show U^2*K*R*S*V₁ = (U^2*K*S*V₁)*R by ring]
    exact (mul_le_mul_of_nonneg_left hPR (by positivity)).trans_eq (by ring)
  exact (add_le_add hFirst hSecond).trans_eq (by dsimp only [Ybudget]; ring)

end DufetelleMath.MathematicalFinance
