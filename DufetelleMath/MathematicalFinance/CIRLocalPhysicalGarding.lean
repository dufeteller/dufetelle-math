/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalSpatialDiagonal
import DufetelleMath.MathematicalFinance.CIRStationaryCoefficientScales
import DufetelleMath.MathematicalFinance.CIRLowerFluxBudgets
import DufetelleMath.MathematicalFinance.CIRHeavyVerticalScore
import DufetelleMath.MathematicalFinance.CIRGardingBudgetClosure

/-! Dissipation of the local stationary CIR equation at each energy weight. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private theorem cirPivot_sq_integral {μ : Measure (ℝ × ℝ)} (u : Lp ℝ 2 μ) :
    (∫ z, (u z)^2 ∂μ) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [pow_two])

/-- The local stationary CIR equation has a Gårding estimate at both weights.
The heavy vertical score uses half of the reserved vertical error budget.
The rank-one current belongs to the supplied source of the local equation. -/
theorem cirStationaryLocalPhysical_garding {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a ξ r D₀ R₀ L₀ Q₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀)
    (hL₀ : 0 ≤ L₀) (hQ₀ : 0 ≤ Q₀)
    (D ρ L : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (hρ : ContDiff ℝ 1 ρ) (hL : Continuous L)
    (hDb : ∀ x, |D x|+|deriv D x| ≤ D₀*a)
    (hρb : ∀ x, |ρ x| ≤ r) (hρd : ∀ x, |ρ x|+|deriv ρ x| ≤ R₀)
    (hLb : ∀ x, |L x| ≤ L₀)
    (aLp DLp cLp LLp σLp qLp : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (haLp : aLp =ᵐ[cirEnergyMeasure ν rate j heavy] fun _ => a)
    (hDLp : DLp =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => D z.1)
    (hcLp : cLp =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => ρ z.1*Real.sqrt a*ξ*Real.sqrt (rate/ν))
    (hLLp : LLp =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => L z.1)
    (hσLp : σLp =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => if heavy then (1+z.2)⁻¹ else 0)
    (hqLp : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, |qLp z| ≤ Q₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false u
    let x := (1-r)/2
    let y := (1-r)/2*ξ^2
    let C₀ := R₀* |ξ| * Real.sqrt (rate/ν)
    let M₁ := C₀*ν/2
    let M₃ := L₀*ν*C₀
    let M₄ := Q₀+ξ^4/(64*(y/4))
    let H₀ := (D₀*rate/ν+C₀*rate)/2
    let H₁ := L₀^2*(rate/ν)/(4*(x/2))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/4))
    let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
    let W := cirLocalSpatialForm hν hr ξ j heavy aLp DLp cLp LLp σLp qLp u u
    (a*(x/2)*‖X‖^2+(y/2)*‖Y‖^2-(M₁+M₃+M₄)*‖S‖^2 -
      (H₀+H₁+H₂)*(a+Real.sqrt a)*‖H‖^2 ≤ W) ∧
    (a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2 →
      let κ := min (a*(x/2)) ((y/2)/2)
      let β := M₁+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*(if heavy then ν+1 else ν)/rate)+κ
      0 < κ ∧ 0 ≤ β ∧ κ*‖u‖^2 ≤ W+β*‖S‖^2) := by
  intro μ S X Y H x y C₀ M₁ M₃ M₄ H₀ H₁ H₂ W
  let c (z : ℝ) := ρ z*Real.sqrt a*ξ*Real.sqrt (rate/ν)
  let p (z : ℝ) := ν/2*c z
  let q (z : ℝ) := D z-p z
  let b (z : ℝ × ℝ) := ν*c z.1
  let e (z : ℝ × ℝ) := (rate/ν)*D z.1-rate*c z.1
  let L₂ (z : ℝ × ℝ) := L z.1
  have hc : ContDiff ℝ 1 c := ((hρ.mul contDiff_const).mul contDiff_const).mul contDiff_const
  have hν₀ : 0 < ν := by linarith
  have hs₀ : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hs₁ : Real.sqrt a ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by simpa using ha₁)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hcb (z : ℝ) : |c z|+|deriv c z| ≤ C₀*Real.sqrt a :=
    cirStationaryCovariance_relativeBound ρ (hρ.differentiable (by norm_num)) hρd z
  have hca (z : ℝ) : |c z| ≤ C₀*Real.sqrt a :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hcb z)
  have hDa (z : ℝ) : |D z| ≤ D₀*a :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hDb z)
  let d (z : ℝ × ℝ) := a/2*X z+ρ z.1*Real.sqrt a*ξ*Y z
  let s (z : ℝ × ℝ) := L z.1*(Real.sqrt (rate*z.2/ν)*S z)
  have hPrincipal := cirLocalPrincipalEnergy_coercivity X Y (ξ := ξ) ha.le
    (hρ.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun z => hρb z.1)
  have hPrincipal' : a*x*‖X‖^2+y*‖Y‖^2 ≤
      ∫ z, d z*X z+ξ^2/2*(Y z)^2 ∂μ := by
    convert hPrincipal using 1
    · dsimp [x, y]
      ring
    · apply integral_congr_ae
      exact ae_of_all _ fun z => by dsimp [d]; ring
  obtain ⟨T, hT, hTag⟩ := exists_cirLocalizedAffineTransport_bound hν hr j heavy D c hD hc hDb hcb
  have hb : AEStronglyMeasurable b μ :=
    (continuous_const.mul (hc.continuous.comp continuous_fst)).aestronglyMeasurable
  have he : AEStronglyMeasurable e μ :=
    ((continuous_const.mul (hD.continuous.comp continuous_fst)).sub
      (continuous_const.mul (hc.continuous.comp continuous_fst))).aestronglyMeasurable
  have hbb : ∀ᵐ z ∂μ, ‖b z‖ ≤ ν*(C₀*Real.sqrt a) := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, show b z = ν*c z.1 from rfl, abs_mul, abs_of_pos hν₀]
    exact mul_le_mul_of_nonneg_left (hca z.1) hν₀.le
  have heb : ∀ᵐ z ∂μ, ‖e z‖ ≤ (rate/ν)*(D₀*a)+rate*(C₀*Real.sqrt a) :=
    ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, show e z = (rate/ν)*D z.1-rate*c z.1 from rfl]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hr.le hν₀.le), abs_of_pos hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (hDa z.1) (by positivity))
        (mul_le_mul_of_nonneg_left (hca z.1) hr.le)
  let Tₐ := cirAffineHorizontalFlux hν hr j heavy hb he hbb heb u
  have hTₐ : Tₐ = T u := by
    apply Lp.ext
    filter_upwards [cirAffineHorizontalFlux_ae hν hr j heavy hb he hbb heb u, hT u]
      with z h₁ h₂
    change Tₐ z = (b z+e z*z.2)*S z/Real.sqrt (rate*z.2/ν) at h₁
    change T u z = (D z.1*(rate*z.2/ν)+c z.1*(ν-rate*z.2))*S z/Real.sqrt (rate*z.2/ν) at h₂
    rw [h₁, h₂]
    dsimp [b,e]
    ring
  have hTgrad : |⟪T u, X⟫_ℝ| ≤ M₁*‖S‖^2+H₀*(a+Real.sqrt a)*‖H‖^2 := by
    have h₁ : (C₀*Real.sqrt a*ν)/2 ≤ M₁ := by
      dsimp [M₁]
      nlinarith only [mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ C₀*ν by positivity)]
    have h₂ : (D₀*a*rate/ν+C₀*Real.sqrt a*rate)/2 ≤ H₀*(a+Real.sqrt a) := by
      dsimp only [H₀]
      have hcross := mul_nonneg (show 0 ≤ D₀*rate/ν by positivity) hs₀
      simp only [div_eq_mul_inv] at hcross ⊢
      nlinarith only [hcross, mul_nonneg (show 0 ≤ C₀*rate by positivity) ha.le]
    exact (hTag u).trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  have hPs : |∫ z, d z*s z ∂μ| ≤ a*(x/2)*‖X‖^2+(y/4)*‖Y‖^2+
      H₁*(a+Real.sqrt a)*‖H‖^2 := by
    have h := cirPrincipalPriceScore_bound_of_horizontalNorm hν hr j heavy (ξ := ξ) ha hr₀ (show 0 < x/2 by positivity)
      (show 0 < y/4 by positivity) (ρ ∘ Prod.fst) L₂
      (hρ.continuous.comp continuous_fst).aestronglyMeasurable (hL.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hρb z.1) (ae_of_all _ fun z => hLb z.1) u X
      (by linarith only [norm_nonneg X])
    have hh : 0 ≤ H₁ := by dsimp [H₁]; positivity
    have hTail : a*H₁ ≤ H₁*(a+Real.sqrt a) :=
      (mul_comm a H₁).le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs₀) hh)
    change |∫ z, d z*L₂ z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ| ≤
      a*(x/2)*‖X‖^2+(y/4)*‖Y‖^2+a*H₁*‖H‖^2 at h
    have heq : (∫ z, d z*s z ∂μ) = ∫ z, d z*L₂ z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [L₂,s,mul_assoc])
    rw [heq]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTail (sq_nonneg ‖H‖)))
  have hTs : |∫ z, T u z*s z ∂μ| ≤ M₃*‖S‖^2+H₂*(a+Real.sqrt a)*‖H‖^2 := by
    have hL₂ : AEStronglyMeasurable L₂ μ := (hL.comp continuous_fst).aestronglyMeasurable
    have hL₂b : ∀ᵐ z ∂μ, ‖L₂ z‖ ≤ L₀ :=
      ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, L₂] using hLb z.1
    have h := cirAffineHorizontalFlux_score_bound hν hr j heavy hb he hL₂ hbb heb hL₂b hL₀ u
    rw [← hTₐ]
    change |∫ z, Tₐ z*L₂ z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ| ≤ _ at h
    have heq : (∫ z, z.2*(S z)^2 ∂μ) = ‖H‖^2 := by
      rw [← cirPivot_sq_integral H]
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u,
        cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hz hy'
      change H z = Real.sqrt z.2*S z at hz
      rw [hz, mul_pow, Real.sq_sqrt hy'.le]
    rw [cirPivot_sq_integral, heq] at h
    have h₁ : L₀*(ν*(C₀*Real.sqrt a)) ≤ M₃ := by
      dsimp [M₃]
      nlinarith only [mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ L₀*ν*C₀ by positivity)]
    have h₂ : L₀*((rate/ν)*(D₀*a)+rate*(C₀*Real.sqrt a)) ≤ H₂*(a+Real.sqrt a) := by
      dsimp [H₂]
      nlinarith only [mul_nonneg (show 0 ≤ L₀*(rate/ν)*D₀ by positivity) hs₀,
        mul_nonneg (show 0 ≤ L₀*rate*C₀ by positivity) ha.le]
    rw [show (fun z => Tₐ z*s z) =
      (fun z => Tₐ z*L₂ z*(Real.sqrt (rate*z.2/ν)*S z)) by funext z; dsimp [s,L₂]; ring]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  have hVertical : |∫ z, (ξ^2/2*Y z)*(σLp z*Real.sqrt z.2*S z) ∂μ| ≤
      (y/4)*‖Y‖^2+ξ^4/(64*(y/4))*‖S‖^2 := by
    cases heavy
    · have hz : (fun z => (ξ^2/2*Y z)*(σLp z*Real.sqrt z.2*S z)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hσLp] with z hz
        simp [hz]
      rw [integral_congr_ae hz, integral_zero, abs_zero]
      positivity
    · have hp : (fun z => (ξ^2/2*Y z)*(σLp z*Real.sqrt z.2*S z)) =ᵐ[μ]
          fun z => (ξ^2/2*Y z)*((1+z.2)⁻¹*Real.sqrt z.2*S z) := by
        filter_upwards [hσLp] with z hz
        simp [hz]
      rw [integral_congr_ae hp]
      exact cirHeavyVerticalScore_energy_bound hν j ξ (show 0 < y/4 by positivity) u
  have hQs : |∫ z, qLp z*(S z)^2 ∂μ| ≤ Q₀*‖S‖^2 := by
    have iS := (Lp.memLp S).integrable_sq
    have iq : Integrable (fun z => qLp z*(S z)^2) μ :=
      iS.bdd_mul (Lp.aestronglyMeasurable qLp) (by simpa only [Real.norm_eq_abs] using hqLp)
    have hp : ∀ᵐ z ∂μ, |qLp z*(S z)^2| ≤ Q₀*(S z)^2 := by
      filter_upwards [hqLp] with z hz
      rw [abs_mul, abs_of_nonneg (sq_nonneg (S z))]
      exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    rw [← cirPivot_sq_integral S, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae iq.abs (iS.const_mul _) hp)
  have hTrep : T u =ᵐ[μ] fun z => (DLp z*(rate*z.2/ν)+cLp z*(ν-rate*z.2))*S z /
      Real.sqrt (rate*z.2/ν) := by
    filter_upwards [hT u, hDLp, hcLp] with z h₁ h₂ h₃
    change DLp z = D z.1 at h₂
    change cLp z = c z.1 at h₃
    rw [h₂, h₃]
    exact h₁
  have hE := cirLocalSpatialForm_diagonal hν hr ξ j heavy aLp DLp cLp LLp σLp qLp
    u (T u) hTrep
  let d₁ (z : ℝ × ℝ) := aLp z/2*X z+cLp z/Real.sqrt (rate/ν)*Y z
  let s₁ (z : ℝ × ℝ) := LLp z*(Real.sqrt (rate*z.2/ν)*S z)
  have hd₁ : d₁ =ᵐ[μ] d := by
    filter_upwards [hcLp, haLp] with z hz ha'
    change cLp z = c z.1 at hz
    change aLp z = a at ha'
    have hs : Real.sqrt (rate/ν) ≠ 0 := (Real.sqrt_pos.2 (div_pos hr hν₀)).ne'
    dsimp only [d₁,d]
    rw [hz, ha']
    dsimp only [c]
    field_simp [hs]
  have hs₁' : s₁ =ᵐ[μ] s := by
    filter_upwards [hLLp] with z hz
    change LLp z = L z.1 at hz
    simp only [s₁, s, hz]
  change _ = (∫ z, d₁ z*X z+ξ^2/2*(Y z)^2 ∂μ) + ⟪T u,X⟫_ℝ +
    ((∫ z, d₁ z*s₁ z ∂μ)+(∫ z, T u z*s₁ z ∂μ) +
      (∫ z, (ξ^2/2*Y z)*(σLp z*Real.sqrt z.2*S z) ∂μ)) +
    ∫ z, qLp z*(S z)^2 ∂μ at hE
  rw [integral_congr_ae (hd₁.mono fun z hz => by simp only [hz] :
      (fun z => d₁ z*X z+ξ^2/2*(Y z)^2) =ᵐ[μ] fun z => d z*X z+ξ^2/2*(Y z)^2),
    integral_congr_ae (by filter_upwards [hd₁, hs₁'] with z hd hs; simp only [hd,hs] :
      (fun z => d₁ z*s₁ z) =ᵐ[μ] fun z => d z*s z),
    integral_congr_ae (hs₁'.mono fun z hz => by simp only [hz] :
      (fun z => T u z*s₁ z) =ᵐ[μ] fun z => T u z*s z)] at hE
  have hBudget : a*(x/2)*‖X‖^2+(y/2)*‖Y‖^2-(M₁+M₃+M₄)*‖S‖^2 -
      (H₀+H₁+H₂)*(a+Real.sqrt a)*‖H‖^2 ≤ W := by
    dsimp only [W]
    nlinarith only [hE, hPrincipal', hTgrad, hPs, hTs, hVertical, hQs,
      neg_abs_le (⟪T u,X⟫_ℝ), neg_abs_le (∫ z, d z*s z ∂μ),
      neg_abs_le (∫ z, T u z*s z ∂μ),
      neg_abs_le (∫ z, (ξ^2/2*Y z)*(σLp z*Real.sqrt z.2*S z) ∂μ),
      neg_abs_le (∫ z, qLp z*(S z)^2 ∂μ), show M₄ = Q₀+ξ^4/(64*(y/4)) from rfl]
  refine ⟨hBudget, fun ha₂ => ?_⟩
  have hM₄ : 0 ≤ M₄ := add_nonneg hQ₀ (by positivity)
  exact cirStationaryGarding_of_variance_tail_budget_at_weight hν hr j heavy
    (dx := x/2) (dy := y/2) (C₀ := M₁+M₃+M₄) (C₁ := H₀+H₁+H₂)
    (by positivity) (by positivity) (by dsimp [M₁,M₃]; positivity)
    (by dsimp [H₀,H₁,H₂]; positivity) ha ha₁ ha₂ u W hBudget

end DufetelleMath.MathematicalFinance
