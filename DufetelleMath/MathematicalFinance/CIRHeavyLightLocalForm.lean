/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyWeakTestWeight
import DufetelleMath.MathematicalFinance.CIRLocalSpatialDiagonal

/-! Transfer of the local stationary spatial forms between the two weights. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

private theorem ae_norm_Lp_top {μ : Measure (ℝ × ℝ)} (b : Lp ℝ ⊤ μ) :
    ∀ᵐ z ∂μ, ‖b z‖ ≤ ‖b‖ := by
  have h : ∀ᵐ z ∂μ, ‖b z‖ₑ ≤ ‖b‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
    exact ae_le_eLpNormEssSup
  exact h.mono fun z hz => by
    rw [← toReal_enorm, ← toReal_enorm]
    exact ENNReal.toReal_mono (by simp) hz

/-- The heavy local form evaluated on a divided compact test equals
the light local form evaluated on the restricted state and the original
test, provided the two coefficient representatives agree. -/
theorem cirLocalSpatialForm_heavy_light_pairing {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a₁ D₁ c₁ L₁ σ₁ q₁ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j true))
    (a₀ D₀ c₀ L₀ q₀ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (ha : a₁ =ᵐ[cirEnergyMeasure ν rate j false] a₀)
    (hD : D₁ =ᵐ[cirEnergyMeasure ν rate j false] D₀)
    (hc : c₁ =ᵐ[cirEnergyMeasure ν rate j false] c₀)
    (hL : L₁ =ᵐ[cirEnergyMeasure ν rate j false] L₀)
    (hq : q₁ =ᵐ[cirEnergyMeasure ν rate j false] q₀)
    (hσ : σ₁ =ᵐ[cirEnergyMeasure ν rate j true] fun z => (1+z.2)⁻¹)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true)) (v : cirInteriorTests) :
    let μ₁ := cirEnergyMeasure ν rate j true
    let μ₀ := cirEnergyMeasure ν rate j false
    let h : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
      dsimp only [μ₀, μ₁]
      rw [cirLightEnergyMeasure_eq_prod, one_smul]
      exact cirLightMeasure_le hν hr j true
    let A := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h
    cirLocalSpatialForm hν hr ξ j true a₁ D₁ c₁ L₁ σ₁ q₁
        u (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v)) =
      cirLocalSpatialForm hν hr ξ j false a₀ D₀ c₀ L₀ 0 q₀
        (A u) (cirInteriorTestOnGraph ν rate μ₀ v) := by
  intro μ₁ μ₀ h A
  let g := cirHeavyDividedInteriorTest v
  let g₁ := cirInteriorTestOnGraph ν rate μ₁ g
  let g₀ := cirInteriorTestOnGraph ν rate μ₀ v
  let S₁ := cirClosedEnergyGraph_component ν rate μ₁ 0
  let X₁ := cirClosedEnergyGraph_component ν rate μ₁ 1
  let Y₁ := cirClosedEnergyGraph_component ν rate μ₁ 2
  let S₀ := cirClosedEnergyGraph_component ν rate μ₀ 0
  let X₀ := cirClosedEnergyGraph_component ν rate μ₀ 1
  let Y₀ := cirClosedEnergyGraph_component ν rate μ₀ 2
  let F₁ := cirLocalHorizontalFlux hν hr j true a₁ D₁ c₁ u
  let F₀ := cirLocalHorizontalFlux hν hr j false a₀ D₀ c₀ (A u)
  let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
  let y (z : ℝ × ℝ) := Real.sqrt z.2
  have huS : S₀ (A u) =ᵐ[μ₀] S₁ u :=
    cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top h 0 u
  have huX : X₀ (A u) =ᵐ[μ₀] X₁ u :=
    cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top h 1 u
  have huY : Y₀ (A u) =ᵐ[μ₀] Y₁ u :=
    cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top h 2 u
  have hAC := Measure.absolutelyContinuous_of_le_smul h
  have hFlux : F₀ =ᵐ[μ₀] F₁ := by
    filter_upwards [cirLocalHorizontalFlux_ae hν hr j false a₀ D₀ c₀ (A u),
      hAC.ae_eq (cirLocalHorizontalFlux_ae hν hr j true a₁ D₁ c₁ u),
      huS, huX, huY, ha, hD, hc] with z h₀ h₁ hS hX hY ha' hD' hc'
    change F₀ z = _ at h₀
    change F₁ z = _ at h₁
    rw [h₀, h₁, hS, hX, hY, ha', hD', hc']
  have hH₁ := cirLocalSpatialForm_integral hν hr ξ j true a₁ D₁ c₁ L₁ σ₁ q₁ u g₁
  have hH₀ := cirLocalSpatialForm_integral hν hr ξ j false a₀ D₀ c₀ L₀ 0 q₀ (A u) g₀
  rw [hH₁, hH₀]
  have i₁ : Integrable (fun z => F₁ z*(X₁ g₁ z+L₁ z*m z*S₁ g₁ z) +
      (ξ^2/2*Y₁ u z)*(Y₁ g₁ z+σ₁ z*y z*S₁ g₁ z)) μ₁ := by
    -- Use the two bounded test coordinates for their integrability.
    let xTest := cirEnergyFluxTestCoordinate hν hr j true false
      (Lp.aestronglyMeasurable L₁) (ae_norm_Lp_top L₁) g₁
    let yTest := cirEnergyFluxTestCoordinate hν hr j true true
      (Lp.aestronglyMeasurable σ₁) (ae_norm_Lp_top σ₁) g₁
    apply (((Lp.memLp F₁).integrable_mul (Lp.memLp xTest)).add
      (((Lp.memLp (Y₁ u)).integrable_mul (Lp.memLp yTest)).const_mul (ξ^2/2))).congr
    filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j true false (Lp.aestronglyMeasurable L₁)
        (ae_norm_Lp_top L₁) g₁,
      cirEnergyFluxTestCoordinate_ae hν hr j true true (Lp.aestronglyMeasurable σ₁)
        (ae_norm_Lp_top σ₁) g₁] with z hx hy
    change xTest z = X₁ g₁ z+L₁ z*m z*S₁ g₁ z at hx
    change yTest z = Y₁ g₁ z+σ₁ z*y z*S₁ g₁ z at hy
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [hx, hy]
    ring
  have i₀ : Integrable (fun z => F₀ z*(X₀ g₀ z+L₀ z*m z*S₀ g₀ z) +
      (ξ^2/2*Y₀ (A u) z)*(Y₀ g₀ z+(0 : Lp ℝ ⊤ μ₀) z*y z*S₀ g₀ z)) μ₀ := by
    let xTest := cirEnergyFluxTestCoordinate hν hr j false false
      (Lp.aestronglyMeasurable L₀) (ae_norm_Lp_top L₀) g₀
    let yTest := cirEnergyFluxTestCoordinate hν hr j false true
      (Lp.aestronglyMeasurable (0 : Lp ℝ ⊤ μ₀)) (ae_norm_Lp_top 0) g₀
    apply (((Lp.memLp F₀).integrable_mul (Lp.memLp xTest)).add
      (((Lp.memLp (Y₀ (A u))).integrable_mul (Lp.memLp yTest)).const_mul (ξ^2/2))).congr
    filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable L₀)
        (ae_norm_Lp_top L₀) g₀,
      cirEnergyFluxTestCoordinate_ae hν hr j false true (Lp.aestronglyMeasurable (0 : Lp ℝ ⊤ μ₀))
        (ae_norm_Lp_top 0) g₀] with z hx hy
    change xTest z = X₀ g₀ z+L₀ z*m z*S₀ g₀ z at hx
    change yTest z = Y₀ g₀ z+(0 : Lp ℝ ⊤ μ₀) z*y z*S₀ g₀ z at hy
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [hx, hy]
    ring
  have iQ₁ : Integrable (fun z => q₁ z*S₁ u z*S₁ g₁ z) μ₁ :=
    (((Lp.memLp (S₁ u)).integrable_mul (Lp.memLp (S₁ g₁))).bdd_mul
      (Lp.aestronglyMeasurable q₁) (ae_norm_Lp_top q₁)).congr
      (ae_of_all _ fun z => (mul_assoc (q₁ z) (S₁ u z) (S₁ g₁ z)).symm)
  have iQ₀ : Integrable (fun z => q₀ z*S₀ (A u) z*S₀ g₀ z) μ₀ :=
    (((Lp.memLp (S₀ (A u))).integrable_mul (Lp.memLp (S₀ g₀))).bdd_mul
      (Lp.aestronglyMeasurable q₀) (ae_norm_Lp_top q₀)).congr
      (ae_of_all _ fun z => (mul_assoc (q₀ z) (S₀ (A u) z) (S₀ g₀ z)).symm)
  rw [← integral_add i₁ iQ₁, ← integral_add i₀ iQ₀]
  let J (z : ℝ × ℝ) := ξ^2/2*Y₁ u z
  let Q (z : ℝ × ℝ) := q₁ z*S₁ u z
  calc
    _ = ∫ z, F₁ z*(m z*fderiv ℝ g.val z (1,0)+L₁ z*m z*g.val z) +
        J z*(y z*fderiv ℝ g.val z (0,1)+(1+z.2)⁻¹*y z*g.val z)+Q z*g.val z ∂μ₁ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ₁ 0 g,
        cirClosedEnergyGraph_component_on_test ν rate μ₁ 1 g,
        cirClosedEnergyGraph_component_on_test ν rate μ₁ 2 g, hσ] with z hs hx hy hz
      change S₁ g₁ z = g.val z at hs
      change X₁ g₁ z = m z*fderiv ℝ g.val z (1,0) at hx
      change Y₁ g₁ z = y z*fderiv ℝ g.val z (0,1) at hy
      simp only [hs, hx, hy, hz, J, Q]
    _ = ∫ z, F₁ z*(m z*fderiv ℝ v.val z (1,0)+L₁ z*m z*v.val z) +
        J z*(y z*fderiv ℝ v.val z (0,1))+Q z*v.val z ∂μ₀ :=
      cirHeavyDividedInteriorTest_localPairing hν hr j F₁ J L₁ Q v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ₀ 0 v,
        cirClosedEnergyGraph_component_on_test ν rate μ₀ 1 v,
        cirClosedEnergyGraph_component_on_test ν rate μ₀ 2 v, Lp.coeFn_zero ℝ ⊤ μ₀,
        hFlux, huS, huY, hL, hq] with z hs hx hy hz hF huS' huY' hL' hq'
      change S₀ g₀ z = v.val z at hs
      change X₀ g₀ z = m z*fderiv ℝ v.val z (1,0) at hx
      change Y₀ g₀ z = y z*fderiv ℝ v.val z (0,1) at hy
      simp only [hs, hx, hy, hz, Pi.zero_apply, zero_mul, add_zero,
        hF, huS', huY', hL', hq', J, Q]

end DufetelleMath.MathematicalFinance
