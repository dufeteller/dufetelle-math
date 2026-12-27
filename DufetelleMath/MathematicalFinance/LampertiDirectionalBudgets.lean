/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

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

open DufetelleMath.Analysis


/-- The second height variation costs one weighted quadratic
occupation, a mixed first variation, and the square of a first variation. -/
theorem abs_lamperti_second_height_response_le
    (w u v a a₁ a₂ P Q : ℝ → ℝ)
    (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (ha : Continuous a) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hP : Continuous P) (hQ : Continuous Q)
    {T B L K P₀ W W₁ W₂ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hP₀ : 0 ≤ P₀)
    (hSign : ∀ s ∈ Icc 0 T, 0 ≤ w s*a₁ s)
    (hBounds : ∀ s ∈ Icc 0 T, |a s| ≤ B ∧ |a₁ s| ≤ L ∧ |a₂ s| ≤ K ∧ |P s| ≤ P₀)
    (hW : (∫ r in (0 : ℝ)..T,|w r|) ≤ W) (hW₁ : (∫ r in (0 : ℝ)..T,|u r|) ≤ W₁)
    (hW₂ : (∫ r in (0 : ℝ)..T,|v r|) ≤ W₂)
    (hEq : ∀ s ∈ Icc 0 T, Q s = -(∫ r in (0 : ℝ)..s,
      w r*a₁ r*Q r+2*u r*a₁ r*P r+w r*a₂ r*(P r)^2+v r*a r)) :
    ∀ s ∈ Icc 0 T, |Q s| ≤ K*P₀^2*W+2*L*P₀*W₁+B*W₂ := by
  let A := fun r => w r*a₁ r
  let f := fun r => a₂ r*(P r)^2
  let g := fun r => 2*a₁ r*P r
  have hF : Continuous f := ha₂.mul (hP.pow 2)
  have hG : Continuous g := (continuous_const.mul ha₁).mul hP
  refine abs_dampedVolterra_response_le_occupation_products A Q w u v f g a
    (hw.mul ha₁) hQ hw hu hv hF hG ha (by positivity) (by positivity) hB
    hSign (fun r hr => ?_) hW hW₁ hW₂ (fun s hs => ?_)
  · obtain ⟨haB,haL,haK,hPB⟩ := hBounds r hr
    refine ⟨?_,?_,haB⟩
    · simp only [f,abs_mul,abs_pow]
      gcongr
    · simp only [g,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
  · rw [hEq s hs]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by dsimp only [A,f,g]; ring)

/-- The height–height–reserve variation is bounded by the integrated
quadratic occupation and products of lower-order variations. -/
theorem abs_lamperti_height_height_reserve_response_le
    (w u v a₁ a₂ a₃ P Q G Y R : ℝ → ℝ)
    (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (ha₃ : Continuous a₃)
    (hP : Continuous P) (hQ : Continuous Q) (hG : Continuous G) (hY : Continuous Y) (hR : Continuous R)
    {T L K M P₀ Q₀ G₀ Y₀ W W₁ W₂ : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀)
    (hG₀ : 0 ≤ G₀) (hY₀ : 0 ≤ Y₀)
    (hSign : ∀ s ∈ Icc 0 T, 0 ≤ w s*a₁ s)
    (hA : ∀ s ∈ Icc 0 T, |a₁ s| ≤ L ∧ |a₂ s| ≤ K ∧ |a₃ s| ≤ M)
    (hJets : ∀ s ∈ Icc 0 T, |P s| ≤ P₀ ∧ |Q s| ≤ Q₀ ∧ |G s| ≤ G₀ ∧ |Y s| ≤ Y₀)
    (hW : (∫ r in (0 : ℝ)..T,|w r|) ≤ W) (hW₁ : (∫ r in (0 : ℝ)..T,|u r|) ≤ W₁)
    (hW₂ : (∫ r in (0 : ℝ)..T,|v r|) ≤ W₂)
    (hEq : ∀ s ∈ Icc 0 T, R s = -(∫ r in (0 : ℝ)..s,
      w r*a₁ r*R r+2*(u r*a₁ r+w r*a₂ r*P r)*Y r+
        (v r*a₁ r+2*u r*a₂ r*P r+w r*(a₃ r*(P r)^2+a₂ r*Q r))*G r)) :
    ∀ s ∈ Icc 0 T, |R s| ≤
      (2*K*P₀*Y₀+(M*P₀^2+K*Q₀)*G₀)*W+(2*L*Y₀+2*K*P₀*G₀)*W₁+L*G₀*W₂ := by
  let A := fun r => w r*a₁ r
  let f := fun r => 2*a₂ r*P r*Y r+(a₃ r*(P r)^2+a₂ r*Q r)*G r
  let g := fun r => 2*a₁ r*Y r+2*a₂ r*P r*G r
  let h := fun r => a₁ r*G r
  have hf : Continuous f := (((continuous_const.mul ha₂).mul hP).mul hY).add
    ((((ha₃.mul (hP.pow 2)).add (ha₂.mul hQ))).mul hG)
  have hg : Continuous g := ((continuous_const.mul ha₁).mul hY).add
    (((continuous_const.mul ha₂).mul hP).mul hG)
  have hh : Continuous h := ha₁.mul hG
  refine abs_dampedVolterra_response_le_occupation_products A R w u v f g h
    (hw.mul ha₁) hR hw hu hv hf hg hh (by positivity) (by positivity) (by positivity)
    hSign (fun r hr => ?_) hW hW₁ hW₂ (fun s hs => ?_)
  · obtain ⟨haL,haK,haM⟩ := hA r hr
    obtain ⟨hPB,hQB,hGB,hYB⟩ := hJets r hr
    have hInner : |a₃ r*(P r)^2+a₂ r*Q r| ≤ M*P₀^2+K*Q₀ := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_pow]
      gcongr
    refine ⟨?_,?_,?_⟩
    · dsimp only [f]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
    · dsimp only [g]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
    · simp only [h,abs_mul]
      gcongr
  · rw [hEq s hs]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by dsimp only [A,f,g,h]; ring)

/-- The height–reserve–reserve response uses one height direction and
one differentiated weight. -/
theorem abs_lamperti_height_reserve_reserve_response_le
    (w u a₁ a₂ a₃ P G H Y S : ℝ → ℝ)
    (hw : Continuous w) (hu : Continuous u)
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (ha₃ : Continuous a₃)
    (hP : Continuous P) (hG : Continuous G) (hH : Continuous H) (hY : Continuous Y) (hS : Continuous S)
    {T L K M P₀ G₀ H₀ Y₀ W W₁ : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hP₀ : 0 ≤ P₀)
    (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀) (hY₀ : 0 ≤ Y₀)
    (hSign : ∀ s ∈ Icc 0 T, 0 ≤ w s*a₁ s)
    (hA : ∀ s ∈ Icc 0 T, |a₁ s| ≤ L ∧ |a₂ s| ≤ K ∧ |a₃ s| ≤ M)
    (hJets : ∀ s ∈ Icc 0 T, |P s| ≤ P₀ ∧ |G s| ≤ G₀ ∧ |H s| ≤ H₀ ∧ |Y s| ≤ Y₀)
    (hW : (∫ r in (0 : ℝ)..T,|w r|) ≤ W) (hW₁ : (∫ r in (0 : ℝ)..T,|u r|) ≤ W₁)
    (hEq : ∀ s ∈ Icc 0 T, S s = -(∫ r in (0 : ℝ)..s,
      w r*a₁ r*S r+2*w r*a₂ r*G r*Y r+
        w r*(a₃ r*(G r)^2+a₂ r*H r)*P r+u r*(a₂ r*(G r)^2+a₁ r*H r))) :
    ∀ s ∈ Icc 0 T, |S s| ≤
      (2*K*G₀*Y₀+(M*G₀^2+K*H₀)*P₀)*W+(K*G₀^2+L*H₀)*W₁ := by
  let A := fun r => w r*a₁ r
  let f := fun r => 2*a₂ r*G r*Y r+(a₃ r*(G r)^2+a₂ r*H r)*P r
  let g := fun r => a₂ r*(G r)^2+a₁ r*H r
  have hf : Continuous f := (((continuous_const.mul ha₂).mul hG).mul hY).add
    ((((ha₃.mul (hG.pow 2)).add (ha₂.mul hH))).mul hP)
  have hg : Continuous g := (ha₂.mul (hG.pow 2)).add (ha₁.mul hH)
  have h := abs_dampedVolterra_response_le_occupation_products
    (C₀ := 2*K*G₀*Y₀+(M*G₀^2+K*H₀)*P₀) (C₁ := K*G₀^2+L*H₀) A S w u (fun _ => 0) f g (fun _ => 0)
    (hw.mul ha₁) hS hw hu continuous_const hf hg continuous_const (by positivity) (by positivity)
    (show (0 : ℝ) ≤ 0 from le_rfl) hSign (fun r hr => ?_) hW hW₁ (show (∫ r in (0 : ℝ)..T,|(0 : ℝ)|) ≤ 0 by simp)
    (fun s hs => ?_)
  · simpa only [zero_mul,add_zero] using h
  · obtain ⟨haL,haK,haM⟩ := hA r hr
    obtain ⟨hPB,hGB,hHB,hYB⟩ := hJets r hr
    have hInner : |a₃ r*(G r)^2+a₂ r*H r| ≤ M*G₀^2+K*H₀ := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_pow]
      gcongr
    refine ⟨?_,?_,by simp⟩
    · dsimp only [f]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
    · dsimp only [g]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_pow]
      gcongr
  · rw [hEq s hs]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by dsimp only [A,f,g]; ring)

/-- The higher jet bounds are homogeneous of degree one or two in the
common size of a height direction. Their coefficients involve only
the base flow and occupations. -/
theorem varianceClock_higher_jet_directional_envelopes
    {B L K M Cₚ Cᵧ G H W D₁ D₂ d P Y W₁ W₂ Q R S : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hCₚ : 0 ≤ Cₚ) (hCᵧ : 0 ≤ Cᵧ) (hG : 0 ≤ G) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hd : 0 ≤ d)
    (hP : 0 ≤ P) (hY : 0 ≤ Y) (hW₁ : 0 ≤ W₁)
    (hP' : P ≤ Cₚ*d) (hY' : Y ≤ Cᵧ*d) (hW₁' : W₁ ≤ D₁*d) (hW₂' : W₂ ≤ D₂*d^2)
    (hQ' : Q ≤ K*P^2*W+2*L*P*W₁+B*W₂)
    (hR' : R ≤ (2*K*P*Y+(M*P^2+K*Q)*G)*W+(2*L*Y+2*K*P*G)*W₁+L*G*W₂)
    (hS' : S ≤ (2*K*G*Y+(M*G^2+K*H)*P)*W+(K*G^2+L*H)*W₁) :
    let Cq := K*Cₚ^2*W+2*L*Cₚ*D₁+B*D₂
    let Cr := (2*K*Cₚ*Cᵧ+(M*Cₚ^2+K*Cq)*G)*W+(2*L*Cᵧ+2*K*Cₚ*G)*D₁+L*G*D₂
    let Cs := (2*K*G*Cᵧ+(M*G^2+K*H)*Cₚ)*W+(K*G^2+L*H)*D₁
    Q ≤ Cq*d^2 ∧ R ≤ Cr*d^2 ∧ S ≤ Cs*d := by
  intro Cq Cr Cs
  have hQd : Q ≤ Cq*d^2 := by
    calc
      _ ≤ K*P^2*W+2*L*P*W₁+B*W₂ := hQ'
      _ ≤ K*(Cₚ*d)^2*W+2*L*(Cₚ*d)*(D₁*d)+B*(D₂*d^2) := by gcongr
      _ = _ := by dsimp only [Cq]; ring
  refine ⟨hQd,?_,?_⟩
  · calc
      _ ≤ (2*K*P*Y+(M*P^2+K*Q)*G)*W+(2*L*Y+2*K*P*G)*W₁+L*G*W₂ := hR'
      _ ≤ (2*K*(Cₚ*d)*(Cᵧ*d)+(M*(Cₚ*d)^2+K*(Cq*d^2))*G)*W+
          (2*L*(Cᵧ*d)+2*K*(Cₚ*d)*G)*(D₁*d)+L*G*(D₂*d^2) := by gcongr
      _ = _ := by dsimp only [Cr]; ring
  · calc
      _ ≤ (2*K*G*Y+(M*G^2+K*H)*P)*W+(K*G^2+L*H)*W₁ := hS'
      _ ≤ (2*K*G*(Cᵧ*d)+(M*G^2+K*H)*(Cₚ*d))*W+(K*G^2+L*H)*(D₁*d) := by gcongr
      _ = _ := by dsimp only [Cs]; ring

/-- On an affine height line the three weights are controlled by total
factor occupation, calendar energy, and quadratic weighted occupation. -/
theorem varianceClock_higher_height_weight_budgets
    {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (u k V : ℝ → ℝ)
    (hu : Continuous u) (hk : Continuous k) (hV : Continuous V)
    (hV₀ : ∀ s, 0 ≤ V s) (huB : ∀ s ∈ Icc 0 T, |u s| ≤ U) :
    let w := fun s => (u s)^2*V s
    let u₁ := fun s => 2*u s*k s*V s
    let u₂ := fun s => 2*(k s)^2*V s
    let κ := Real.sqrt (∫ s in (0 : ℝ)..T,(k s)^2)
    let V₂ := Real.sqrt (∫ s in (0 : ℝ)..T,(V s)^2)
    let V₁ := ∫ s in (0 : ℝ)..T,V s
    let A := ∫ s in (0 : ℝ)..T,(k s)^2*V s
    (∫ s in (0 : ℝ)..T,|w s|) ≤ U^2*V₁ ∧
    (∫ s in (0 : ℝ)..T,|u₁ s|) ≤ (2*U*V₂)*κ ∧
    (∫ s in (0 : ℝ)..T,|u₂ s|) = 2*A := by
  intro w u₁ u₂ κ V₂ V₁ A
  have hW : Continuous w := (hu.pow 2).mul hV
  have hU₁ : Continuous u₁ := (((continuous_const.mul hu).mul hk).mul hV)
  have hU₂ : Continuous u₂ := (continuous_const.mul (hk.pow 2)).mul hV
  refine ⟨?_,?_,?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT (hW.abs.intervalIntegrable _ _)
      ((continuous_const.mul hV).intervalIntegrable _ _) (fun s hs => ?_)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hV₀ s))]
    have h := pow_le_pow_left₀ (abs_nonneg _) (huB s hs) 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (hV₀ s)
  · calc
      _ ≤ ∫ s in (0 : ℝ)..T,(2*U)*(|k s| * |V s|) := by
        refine intervalIntegral.integral_mono_on hT (hU₁.abs.intervalIntegrable _ _)
          ((continuous_const.mul (hk.abs.mul hV.abs)).intervalIntegrable _ _) (fun s hs => ?_)
        simp only [u₁,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        have h := mul_le_mul_of_nonneg_left (huB s hs) (by norm_num : 0 ≤ (2 : ℝ))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
          (abs_nonneg _)).trans_eq (by ring)
      _ ≤ (2*U)*(κ*V₂) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_clock_mul_abs_le hk hV hT) (by positivity)
      _ = _ := by ring
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change |u₂ s| = 2*((k s)^2*V s)
    rw [abs_of_nonneg (show 0 ≤ u₂ s from mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hV₀ s))]
    dsimp only [u₂]
    ring

end DufetelleMath.MathematicalFinance
