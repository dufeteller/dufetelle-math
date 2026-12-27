/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import DufetelleMath.MathematicalFinance.CIRCenteredEnergyGraph

/-! Conservation of the original gamma marginal by the closed horizontal CIR current. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- Take the original gamma mean of the physical horizontal flux from its
normalized square-integrable representative at the light weight. -/
noncomputable def cirLightFluxGammaMoment {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) :
    Lp ℝ 2 (cirEnergyMeasure ν rate j false) →L[ℝ]
      Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j false :=
    by simpa only [one_smul] using cirLightMeasure_le hν hr j false
  exact (productL2FactorPairing w (cirGammaFactorMoment_memLp hν hr).2).comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ)

theorem cirLightFluxGammaMoment_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    (F : Lp ℝ 2 (cirEnergyMeasure ν rate j false)) :
    cirLightFluxGammaMoment hν hr j F =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => ∫ y, Real.sqrt (rate*y/ν)*F (x,y) ∂gammaMeasure ν rate := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j false :=
    by simpa only [one_smul] using cirLightMeasure_le hν hr j false
  let f := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ F
  refine (productL2FactorPairing_ae w (cirGammaFactorMoment_memLp hν hr).2 f).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ F)] with x hx
  exact integral_congr_ae (hx.mono fun y hy => congrArg (Real.sqrt (rate*y/ν)*·) hy)

private theorem cirSupport_gamma_slice {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun y => f (x,y)) := by
  apply (hf.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hf.image continuous_snd).isClosed
  intro y hy
  by_contra hn
  exact hy (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y),h,rfl⟩))

/-- The closed normalized linearized current has zero physical gamma mean
for price-dependent coefficients. -/
theorem cirLinearizedHorizontalFlux_light_gammaMoment_zero {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)) (a₀ D₀ c₀ : ℝ → ℝ)
    (ha : a =ᵐ[cirEnergyMeasure ν rate j false] fun z => a₀ z.1)
    (hD : D =ᵐ[cirEnergyMeasure ν rate j false] fun z => D₀ z.1)
    (hc : c =ᵐ[cirEnergyMeasure ν rate j false] fun z => c₀ z.1)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    cirLightFluxGammaMoment hν hr j (cirLinearizedHorizontalFlux hν hr j false a D c u) = 0 := by
  let μ := cirEnergyMeasure ν rate j false
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let F := cirLinearizedHorizontalFlux hν hr j false a D c
  let P := cirLightFluxGammaMoment hν hr j
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j false)
  have hPos : ∀ᵐ y ∂γ, 0 < y := by
    let : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hy₀
    exact lt_of_le_of_ne hy hy₀.symm
  change P (F u) = 0
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
    (isClosed_eq (P.continuous.comp F.continuous) continuous_const) ?_
  intro v
  let X := cirInteriorTestOnGraph ν rate μ v
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 X
  let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 X
  have hv (i : Fin 3) := Measure.ae_ae_of_ae_prod (hAC.ae_eq (cirClosedEnergyGraph_component_on_test ν rate μ i v))
  have hF := Measure.ae_ae_of_ae_prod (hAC.ae_eq (cirLinearizedHorizontalFlux_ae hν hr j false a D c X))
  obtain ⟨hk,hkx⟩ := cirClosedEnergyFactorMoment_on_test hν hr j false v
  change P (F X) = 0
  apply Lp.ext
  filter_upwards [cirLightFluxGammaMoment_ae hν hr j (F X),
    hk,hkx,hv 0,hv 1,hv 2,hF,Measure.ae_ae_of_ae_prod (hAC.ae_eq ha),
    Measure.ae_ae_of_ae_prod (hAC.ae_eq hD),Measure.ae_ae_of_ae_prod (hAC.ae_eq hc),Lp.coeFn_zero ℝ 2 w]
    with x hx hkx₀ hkx₁ h₀ h₁ h₂ hf haₓ hDₓ hcₓ hzero
  let f (y : ℝ) := v.val (x,y)
  let fx (y : ℝ) := fderiv ℝ v.val (x,y) (1,0)
  have hs : ContDiff ℝ ∞ v.val := v.prop.1
  have hslice : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hf₀ : ContDiff ℝ ∞ f := hs.comp (by fun_prop)
  have hfC : HasCompactSupport f := cirSupport_gamma_slice v.prop.2.1 x
  have hfP : tsupport f ⊆ Ioi 0 := fun y hy => v.prop.2.2 (tsupport_comp_subset_preimage v.val hslice hy)
  have hfx : Continuous (fun z : ℝ × ℝ => fderiv ℝ v.val z (1,0)) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfxC : HasCompactSupport fx := cirSupport_gamma_slice (v.prop.2.1.fderiv_apply (𝕜 := ℝ) (1,0)) x
  have hInt : Integrable (fun y => m y*fx y) γ :=
    ((show Continuous m by unfold m; fun_prop).mul (hfx.comp hslice)).integrable_of_hasCompactSupport hfxC.mul_left
  have hfy (y : ℝ) : deriv f y = fderiv ℝ v.val (x,y) (0,1) := by
    have hxy : HasDerivAt (fun s : ℝ => (x,s)) (0,1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hs.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y hxy).deriv
  rw [hx,hzero]
  change (∫ y, Real.sqrt (m y)*F X (x,y) ∂γ) = 0
  rw [← integral_cirCenteredHorizontalFlux_eq_zero hν hr (a₀ x) (c₀ x) (D₀ x) f fx hf₀ hfC hfP hInt]
  apply integral_congr_ae
  filter_upwards [h₀,h₁,h₂,hf,haₓ,hDₓ,hcₓ,hPos] with y hS hX hY hF' ha' hD' hc' hy
  let R := Real.sqrt (rate/ν)
  let s := Real.sqrt (m y)
  have hm : 0 < m y := div_pos (mul_pos hr hy) (by linarith)
  have hs₀ : s ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  have hR : R ≠ 0 := (Real.sqrt_pos.2 (div_pos hr (by linarith))).ne'
  have hprod : s = R*Real.sqrt y := by
    change Real.sqrt (rate*y/ν) = _
    rw [show rate*y/ν = (rate/ν)*y by ring,Real.sqrt_mul (by positivity)]
  change cirClosedEnergyGraph_component ν rate μ 0 X (x,y) = f y at hS
  change cirClosedEnergyGraph_component ν rate μ 1 X (x,y) = s*fx y at hX
  change cirClosedEnergyGraph_component ν rate μ 2 X (x,y) = Real.sqrt y*fderiv ℝ v.val (x,y) (0,1) at hY
  rw [← hfy y] at hY
  rw [hF',ha',hD',hc',hS,hX,hY,hkx₀,hkx₁]
  dsimp only [cirCenteredHorizontalFlux]
  change s * ((a₀ x)/2*(s*fx y-s*(∫ z, m z*fx z ∂γ))+
    c₀ x/R*(Real.sqrt y*deriv f y)+((D₀ x*m y+c₀ x*(ν-rate*y))*f y-
      (D₀ x*m y+c₀ x*(ν-rate*y)/2)*(∫ z, m z*f z ∂γ))/s) = _
  have hs₂ : s^2 = m y := Real.sq_sqrt hm.le
  have hRy : s/R*Real.sqrt y = y := by
    rw [hprod,mul_div_cancel_left₀ _ hR,← sq,Real.sq_sqrt hy.le]
  have he₀ : s*(a₀ x/2*(s*fx y-s*(∫ z, m z*fx z ∂γ))) =
      a₀ x*m y*(fx y-(∫ z, m z*fx z ∂γ))/2 := by
    rw [← hs₂]
    ring
  have he₁ : s*(c₀ x/R*(Real.sqrt y*deriv f y)) = c₀ x*y*deriv f y := by
    calc
      _ = c₀ x*(s/R*Real.sqrt y)*deriv f y := by ring
      _ = _ := by rw [hRy]
  rw [mul_add,mul_add,he₀,he₁,mul_div_cancel₀ _ hs₀]
  dsimp only [m]
  ring

end DufetelleMath.MathematicalFinance
