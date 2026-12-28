/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredEnergyGraph
import DufetelleMath.MathematicalFinance.CIRWeightedHardy
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Realization of stationary CIR moment and affine flux terms on the physical energy graph. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private theorem cirMoment_price_locallyFinite (j : ℝ) :
    IsLocallyFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)

/-- Pair any coordinate of a closed physical jet with a fixed square-integrable
profile in the original gamma factor. -/
noncomputable def cirClosedEnergyFactorMoment {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate)) (i : Fin 3) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := cirMoment_price_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j heavy := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  exact (productL2FactorPairing w hψ).comp ((Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ).comp
    (cirClosedEnergyGraph_component ν rate _ i))

/-- The moment is the integral under the original gamma law for almost every
price coordinate, at either level of the energy graph. -/
theorem cirClosedEnergyFactorMoment_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate)) (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyFactorMoment hν hr j heavy hψ i u
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => ∫ y, ψ y * cirClosedEnergyGraph_component ν rate _ i u (x,y) ∂gammaMeasure ν rate := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := cirMoment_price_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j heavy := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let state := cirClosedEnergyGraph_component ν rate _ i u
  let f := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ state
  refine (productL2FactorPairing_ae w hψ f).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ state)] with x hx
  exact integral_congr_ae (hx.mono fun y hy => congrArg (ψ y * ·) hy)

/-- The factor and its square root supply the two square-integrable profiles
for the normalized moment and its first price derivative. -/
theorem cirGammaFactorMoment_memLp {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    let γ := gammaMeasure ν rate
    let m (y : ℝ) := rate*y/ν
    MemLp m 2 γ ∧ MemLp (fun y => Real.sqrt (m y)) 2 γ := by
  intro γ m
  have hν₀ : 0 < ν := by linarith
  have hm : Continuous m := by unfold m; fun_prop
  obtain ⟨h1,h2,-⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  have iM : Integrable m γ := by
    by_contra hi
    change (∫ y, m y ∂γ) = 1 at h1
    rw [integral_undef hi] at h1
    norm_num at h1
  have iM2 : Integrable (fun y => (m y)^2) γ := by
    by_contra hi
    change (∫ y, (m y)^2 ∂γ) = 1 + 1/ν at h2
    rw [integral_undef hi] at h2
    exact (show 0 < 1+1/ν by positivity).ne h2
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr iM2,
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp hm).aestronglyMeasurable).mpr ?_⟩
  refine iM.congr ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  exact (Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy) hν₀.le)).symm

/-- On smooth tests the two bounded moments recover the normalized moment
of the density and the same moment of its ordinary price derivative. -/
theorem cirClosedEnergyFactorMoment_on_test {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let γ := gammaMeasure ν rate
    let m (y : ℝ) := rate*y/ν
    let jet := cirInteriorTestOnGraph ν rate μ u
    (cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 jet
      =ᵐ[w] fun x => ∫ y, m y * u.val (x,y) ∂γ) ∧
    (cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 jet
      =ᵐ[w] fun x => ∫ y, m y * fderiv ℝ u.val (x,y) (1,0) ∂γ) := by
  intro μ w γ m jet
  let : IsLocallyFiniteMeasure w := cirMoment_price_locallyFinite j
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have h1 : ∀ᵐ y ∂γ, 0 ≤ m y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy => by
    exact div_nonneg (mul_nonneg hr.le hy) (by linarith)
  have hv (i : Fin 3) := Measure.ae_ae_of_ae_prod
    ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)).ae_eq
      (cirClosedEnergyGraph_component_on_test ν rate μ i u))
  constructor
  · refine (cirClosedEnergyFactorMoment_ae hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 jet).trans ?_
    filter_upwards [hv 0] with x hx
    exact integral_congr_ae (hx.mono fun y hy => congrArg (m y * ·) hy)
  · refine (cirClosedEnergyFactorMoment_ae hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 jet).trans ?_
    filter_upwards [hv 1] with x hx
    apply integral_congr_ae
    filter_upwards [hx, h1] with y hy hm
    change cirClosedEnergyGraph_component ν rate μ 1 jet (x,y) =
      Real.sqrt (m y) * fderiv ℝ u.val (x,y) (1,0) at hy
    rw [hy, ← mul_assoc, ← sq, Real.sq_sqrt hm]

private theorem integral_cirPriceBand_div_weight (j : ℝ) (g φ : ℝ → ℝ) :
    (∫ x, g x*(φ x/cirPriceBandWeight j x)
      ∂volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) = ∫ x, g x*φ x := by
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  change (∫ x, g x*(φ x/cirPriceBandWeight j x)
    ∂volume.withDensity (fun x => ENNReal.ofReal (cirPriceBandWeight j x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hW.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hp : 0 < cirPriceBandWeight j x := Real.exp_pos _
    change (ENNReal.ofReal (cirPriceBandWeight j x)).toReal •
      (g x*(φ x/cirPriceBandWeight j x)) = g x*φ x
    rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul]
    field_simp

private theorem exists_cirPriceDistributionPairing (j : ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hC : HasCompactSupport φ) :
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    ∃ L : Lp ℝ 2 w →L[ℝ] ℝ,
      ∀ g : Lp ℝ 2 w, L g = ∫ x, g x * (φ x/cirPriceBandWeight j x) ∂w := by
  intro w
  let : IsLocallyFiniteMeasure w := cirMoment_price_locallyFinite j
  let b (x : ℝ) := φ x / cirPriceBandWeight j x
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hb : Continuous b := hφ.div hW fun _ => (Real.exp_pos _).ne'
  have hbC : HasCompactSupport b := by
    apply hC.mono'
    intro x hx
    apply subset_tsupport
    exact fun hz => hx (by simp [b, show φ x = 0 from hz])
  let h : MemLp b 2 w := hb.memLp_of_hasCompactSupport hbC
  let L := innerSL ℝ (h.toLp b)
  refine ⟨L, fun g => ?_⟩
  rw [show L g = ⟪h.toLp b, g⟫_ℝ from rfl, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx, mul_comm, b]

/-- Moment and weighted price derivative satisfy the ordinary weak price
derivative identity throughout the physical energy graph. -/
theorem cirClosedEnergyFactorMoment_price_weak {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
    let X := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
    (∫ x, X u x * φ x) = -(∫ x, M u x * deriv φ x) := by
  intro M X
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let μ := cirEnergyMeasure ν rate j heavy
  let jet := cirInteriorTestOnGraph ν rate μ
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  obtain ⟨L, hL⟩ := exists_cirPriceDistributionPairing j hφ.continuous hC
  have hcD : Continuous (deriv φ) := ((contDiff_infty_iff_deriv.mp hφ).2).continuous
  obtain ⟨R, hR⟩ := exists_cirPriceDistributionPairing j hcD hC.deriv
  have hPass : L (X u) = -R (M u) := by
    refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
      (isClosed_eq (L.continuous.comp X.continuous) ((R.continuous.comp M.continuous).neg)) ?_
    intro v
    change L (X (jet v)) = -R (M (jet v))
    rw [hL, hR]
    obtain ⟨hM, hX⟩ := cirClosedEnergyFactorMoment_on_test hν hr j heavy v
    let m (y : ℝ) := rate*y/ν
    let F (z : ℝ × ℝ) := m z.2*v.val z
    let f (x : ℝ) := ∫ y, F (x,y) ∂γ
    have hv : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val ∧
        tsupport v.val ⊆ {z : ℝ × ℝ | 0 < z.2} := v.prop
    have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => m z.2) := by unfold m; fun_prop
    have hF : ContDiff ℝ ∞ F := hm.mul hv.1
    have hFC : HasCompactSupport F := hv.2.1.mul_left
    obtain ⟨hf, hfC, hD⟩ := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hF hFC
    have hD' (x : ℝ) : deriv f x = ∫ y, m y * fderiv ℝ v.val (x,y) (1,0) ∂γ := by
      rw [hD]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have h₁ : HasFDerivAt (fun z : ℝ × ℝ => m z.2)
            ((rate/ν) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x,y) := by
          have he : (fun z : ℝ × ℝ => m z.2) = fun z : ℝ × ℝ => (rate/ν)*z.2 := by
            funext z
            unfold m
            ring
          rw [he]
          simpa only using (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y))).const_mul (rate/ν)
        have h₂ := (hv.1.differentiable (by simp) (x,y)).hasFDerivAt
        change fderiv ℝ F (x,y) (1,0) = _
        rw [show fderiv ℝ F (x,y) = _ from (h₁.fun_mul h₂).fderiv]
        simp
    have hK : M (jet v) =ᵐ[w] f := hM
    have hKx : X (jet v) =ᵐ[w] deriv f :=
      hX.trans (ae_of_all _ fun x => (hD' x).symm)
    rw [integral_congr_ae (hKx.mono fun _ hx => congrArg (· * _) hx),
      integral_congr_ae (hK.mono fun _ hx => congrArg (· * _) hx),
      integral_cirPriceBand_div_weight, integral_cirPriceBand_div_weight]
    have i₁ : Integrable (fun x => deriv f x * φ x) volume :=
      (((contDiff_infty_iff_deriv.mp hf).2.continuous).mul hφ.continuous)
        |>.integrable_of_hasCompactSupport hC.mul_left
    have i₂ : Integrable (fun x => f x * deriv φ x) volume :=
      (hf.continuous.mul hcD).integrable_of_hasCompactSupport hfC.mul_right
    have i₃ : Integrable (fun x => f x * φ x) volume :=
      (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hC.mul_left
    have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt) i₂ i₁ i₃
    linarith only [hIBP]
  rwa [hL, hR, integral_cirPriceBand_div_weight, integral_cirPriceBand_div_weight] at hPass

/-- Divide the affine state current by the square root of the normalized
factor before pairing it against the price energy coordinate. -/
noncomputable def cirAffineHorizontalFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b : ℝ × ℝ → ℝ} {A B : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  (Real.sqrt (rate/ν))⁻¹ •
    ((boundedRealLpMultiplier ha hA).comp (cirClosedEnergyGraph_hardyMul hν hr j heavy true) +
     (boundedRealLpMultiplier hb hB).comp (cirClosedEnergyGraph_hardyMul hν hr j heavy false))

/-- The closed-graph flux agrees with the physical affine current, on the
whole graph and almost everywhere under either stationary energy weight. -/
theorem cirAffineHorizontalFlux_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b : ℝ × ℝ → ℝ} {A B : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirAffineHorizontalFlux hν hr j heavy ha hb hA hB u =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => (a z+b z*z.2)*cirClosedEnergyGraph_component ν rate _ 0 u z /
        Real.sqrt (rate*z.2/ν) := by
  let P := cirClosedEnergyGraph_hardyMul hν hr j heavy true u
  let Q := cirClosedEnergyGraph_hardyMul hν hr j heavy false u
  let aP := boundedRealLpMultiplier ha hA P
  let bQ := boundedRealLpMultiplier hb hB Q
  let k := Real.sqrt (rate/ν)
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hr (by linarith))
  change (k⁻¹ • (aP+bQ) : Lp ℝ 2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul k⁻¹ (aP+bQ), Lp.coeFn_add aP bQ,
    boundedRealLpMultiplier_ae ha hA P, boundedRealLpMultiplier_ae hb hB Q,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy true u,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hs ht hp hq hP hQ hz
  change P z = (Real.sqrt z.2)⁻¹ * cirClosedEnergyGraph_component ν rate _ 0 u z at hP
  change Q z = Real.sqrt z.2 * cirClosedEnergyGraph_component ν rate _ 0 u z at hQ
  rw [hs, Pi.smul_apply, ht, Pi.add_apply, hp, hq, hP, hQ, smul_eq_mul,
    show rate*z.2/ν = (rate/ν)*z.2 by ring, Real.sqrt_mul (div_nonneg hr.le (by linarith))]
  change k⁻¹ * _ = _ / (k * Real.sqrt z.2)
  have hsq := Real.sq_sqrt hz.le
  have hne := (Real.sqrt_pos.2 hz).ne'
  field_simp [hk.ne', hne]
  linear_combination (b z * cirClosedEnergyGraph_component ν rate _ 0 u z) * hsq

/-- A smooth factor pairing and its matched horizontal energy pairing
commute with the ordinary weak price derivative on the physical graph. -/
theorem cirClosedEnergyFactorPairing_price_weak {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    {ψ ψx : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (iψ : MemLp ψ 2 (gammaMeasure ν rate)) (iψx : MemLp ψx 2 (gammaMeasure ν rate))
    (hψx : ∀ᵐ y ∂gammaMeasure ν rate, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy iψ 0
    let X := cirClosedEnergyFactorMoment hν hr j heavy iψx 1
    (∫ x, X u x * φ x) = -(∫ x, M u x * deriv φ x) := by
  intro M X
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let μ := cirEnergyMeasure ν rate j heavy
  let jet := cirInteriorTestOnGraph ν rate μ
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  obtain ⟨L, hL⟩ := exists_cirPriceDistributionPairing j hφ.continuous hC
  have hcD : Continuous (deriv φ) := ((contDiff_infty_iff_deriv.mp hφ).2).continuous
  obtain ⟨R, hR⟩ := exists_cirPriceDistributionPairing j hcD hC.deriv
  have hPass : L (X u) = -R (M u) := by
    refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
      (isClosed_eq (L.continuous.comp X.continuous) ((R.continuous.comp M.continuous).neg)) ?_
    intro v
    change L (X (jet v)) = -R (M (jet v))
    rw [hL, hR]
    let : IsLocallyFiniteMeasure w := cirMoment_price_locallyFinite j
    have hJet (i : Fin 3) := Measure.ae_ae_of_ae_prod
      ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)).ae_eq
        (cirClosedEnergyGraph_component_on_test ν rate μ i v))
    let F (z : ℝ × ℝ) := ψ z.2*v.val z
    let f (x : ℝ) := ∫ y, F (x,y) ∂γ
    have hv : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val ∧
        tsupport v.val ⊆ {z : ℝ × ℝ | 0 < z.2} := v.prop
    have hF : ContDiff ℝ ∞ F := (hψ.comp contDiff_snd).mul hv.1
    have hFC : HasCompactSupport F := hv.2.1.mul_left
    obtain ⟨hf, hfC, hD⟩ := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hF hFC
    have hD' (x : ℝ) : deriv f x = ∫ y, ψ y * fderiv ℝ v.val (x,y) (1,0) ∂γ := by
      rw [hD]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have h₁ := ((hψ.differentiable (by simp) y).hasFDerivAt).comp (x,y)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
        have h₂ := (hv.1.differentiable (by simp) (x,y)).hasFDerivAt
        change fderiv ℝ F (x,y) (1,0) = _
        rw [show fderiv ℝ F (x,y) = _ from (h₁.fun_mul h₂).fderiv]
        simp
    have hK : M (jet v) =ᵐ[w] f := by
      refine (cirClosedEnergyFactorMoment_ae hν hr j heavy iψ 0 (jet v)).trans ?_
      filter_upwards [hJet 0] with x hx
      exact integral_congr_ae (hx.mono fun y hy => congrArg (ψ y * ·) hy)
    have hKx : X (jet v) =ᵐ[w] deriv f := by
      refine (cirClosedEnergyFactorMoment_ae hν hr j heavy iψx 1 (jet v)).trans ?_
      filter_upwards [hJet 1] with x hx
      rw [hD']
      apply integral_congr_ae
      filter_upwards [hx, hψx] with y hy hw
      change cirClosedEnergyGraph_component ν rate μ 1 (jet v) (x,y) =
        Real.sqrt (rate*y/ν) * fderiv ℝ v.val (x,y) (1,0) at hy
      change ψx y * cirClosedEnergyGraph_component ν rate μ 1 (jet v) (x,y) =
        ψ y * fderiv ℝ v.val (x,y) (1,0)
      rw [hy, ← mul_assoc, hw]
    rw [integral_congr_ae (hKx.mono fun _ hx => congrArg (· * _) hx),
      integral_congr_ae (hK.mono fun _ hx => congrArg (· * _) hx),
      integral_cirPriceBand_div_weight, integral_cirPriceBand_div_weight]
    have i₁ : Integrable (fun x => deriv f x * φ x) volume :=
      (((contDiff_infty_iff_deriv.mp hf).2.continuous).mul hφ.continuous)
        |>.integrable_of_hasCompactSupport hC.mul_left
    have i₂ : Integrable (fun x => f x * deriv φ x) volume :=
      (hf.continuous.mul hcD).integrable_of_hasCompactSupport hfC.mul_right
    have i₃ : Integrable (fun x => f x * φ x) volume :=
      (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hC.mul_left
    have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt) i₂ i₁ i₃
    linarith only [hIBP]
  rwa [hL, hR, integral_cirPriceBand_div_weight, integral_cirPriceBand_div_weight] at hPass

end DufetelleMath.MathematicalFinance
