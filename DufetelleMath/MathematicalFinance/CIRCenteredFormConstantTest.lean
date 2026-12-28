/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMeanOrthogonality
import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! The centered light CIR form vanishes on factor-constant tests. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private theorem cirClosedConstantMeanLift_component_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) (i : Fin 3) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph_component ν rate μ i (cirClosedConstantMeanLift hν hr j heavy v) =ᵐ[μ] fun z =>
      cirConstantPriceJet ν rate (cirClosedEnergyMarginal hν hr j heavy v)
        (cirClosedEnergyMarginalDerivative hν hr j heavy v) z i := by
  intro μ
  let P := cirClosedConstantMeanLift hν hr j heavy v
  let S := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  filter_upwards [S.coeFn_compLpL P.val,cirClosedConstantMeanLift_ae hν hr j heavy v] with z hS hP
  change S.compLpL 2 μ P.val z = _ at hS ⊢
  change P.val z = _ at hP
  rw [hS,hP]
  rfl

/-- The closed physical light form of a zero-marginal state pairs to zero
with every factor-constant lift. Its horizontal flux has zero gamma mean,
and the test has zero factor derivative and zero integrated reaction. -/
theorem cirLinearizedSpatialForm_light_constantTest_zero {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)) (a₀ D₀ c₀ L₀ q₀ : ℝ → ℝ)
    (ha : a =ᵐ[cirEnergyMeasure ν rate j false] fun z => a₀ z.1)
    (hD : D =ᵐ[cirEnergyMeasure ν rate j false] fun z => D₀ z.1)
    (hc : c =ᵐ[cirEnergyMeasure ν rate j false] fun z => c₀ z.1)
    (hL : L =ᵐ[cirEnergyMeasure ν rate j false] fun z => L₀ z.1)
    (hq : q =ᵐ[cirEnergyMeasure ν rate j false] fun z => q₀ z.1)
    (u v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
    cirLinearizedSpatialForm hν hr ξ j false a D c L 0 q u
      (cirClosedConstantMeanLift hν hr j false v) = 0 := by
  let μ := cirEnergyMeasure ν rate j false
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let F := cirLinearizedHorizontalFlux hν hr j false a D c u
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let P := cirClosedConstantMeanLift hν hr j false v
  let M := cirClosedEnergyMarginal hν hr j false
  let Z := cirClosedEnergyMarginalDerivative hν hr j false
  let m (y : ℝ) := Real.sqrt (rate*y/ν)
  let H (z : ℝ × ℝ) := (m z.2*F z)*(Z v z.1+L₀ z.1*M v z.1)
  let R (z : ℝ × ℝ) := S u z*(q₀ z.1*M v z.1)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  have hS : S P =ᵐ[μ] fun z => M v z.1 := cirClosedConstantMeanLift_state_ae hν hr j false v
  have hX : X P =ᵐ[μ] fun z => m z.2*Z v z.1 := cirClosedConstantMeanLift_component_ae hν hr j false v 1
  have hY : Y P =ᵐ[μ] fun _ => 0 := cirClosedConstantMeanLift_component_ae hν hr j false v 2
  let XS := cirEnergyFluxTestCoordinate hν hr j false false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) P
  have eH : (fun z => F z*XS z) =ᵐ[μ] H := by
    filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable L)
        (ae_norm_le_Lp_top L) P,hS,hX,hL] with z hx hs hX' hl
    change XS z = X P z+L z*m z.2*S P z at hx
    rw [hx,hs,hX',hl]
    dsimp only [H]
    ring
  have eR : (fun z => q z*S u z*S P z) =ᵐ[μ] R := by
    filter_upwards [hS,hq] with z hs hq'
    rw [hs,hq']
    dsimp only [R]
    ring
  have iH : Integrable H μ := ((Lp.memLp F).integrable_mul (Lp.memLp XS)).congr eH
  have iR : Integrable R μ := by
    apply (((Lp.memLp (S u)).integrable_mul (Lp.memLp (S P))).bdd_mul
      (Lp.aestronglyMeasurable q) (ae_norm_le_Lp_top q)).congr
    have e : (fun z => q z*(S u z*S P z)) =ᵐ[μ] fun z => q z*S u z*S P z :=
      ae_of_all _ fun z => (mul_assoc _ _ _).symm
    exact e.trans eR
  have hF0 := cirLinearizedHorizontalFlux_light_gammaMoment_zero hν hr j a D c a₀ D₀ c₀ ha hD hc u
  change cirLightFluxGammaMoment hν hr j F = 0 at hF0
  have hFAE : ∀ᵐ x ∂w, (∫ y, m y*F (x,y) ∂γ) = 0 := by
    have he := cirLightFluxGammaMoment_ae hν hr j F
    rw [hF0] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 w)
  have hUAE : ∀ᵐ x ∂w, (∫ y, S u (x,y) ∂γ) = 0 := by
    have he := cirClosedEnergyMarginal_ae hν hr j false u
    rw [hu] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 w)
  have hH0 : (∫ z, H z ∂μ) = 0 := by
    rw [hμ,integral_prod H (hμ ▸ iH)]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂w := by
        apply integral_congr_ae
        filter_upwards [hFAE] with x hx
        change (∫ y, (m y*F (x,y))*(Z v x+L₀ x*M v x) ∂γ) = 0
        rw [integral_mul_const,hx,zero_mul]
      _ = 0 := integral_zero _ _
  have hR0 : (∫ z, R z ∂μ) = 0 := by
    rw [hμ,integral_prod R (hμ ▸ iR)]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂w := by
        apply integral_congr_ae
        filter_upwards [hUAE] with x hx
        change (∫ y, S u (x,y)*(q₀ x*M v x) ∂γ) = 0
        rw [integral_mul_const,hx,zero_mul]
      _ = 0 := integral_zero _ _
  rw [cirLinearizedSpatialForm_integral]
  have he : (∫ z, F z*(X P z+L z*m z.2*S P z)+
      (ξ^2/2*Y u z)*(Y P z+(0 : Lp ℝ ⊤ μ) z*Real.sqrt z.2*S P z) ∂μ) = ∫ z, H z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hS,hX,hY,hL,Lp.coeFn_zero ℝ ⊤ μ] with z hs hx hy hl hz
    change (0 : Lp ℝ ⊤ μ) z = 0 at hz
    simp only [hs,hx,hy,hl,hz,zero_mul,mul_zero,add_zero]
    dsimp only [H,m]
    ring
  rw [he,integral_congr_ae eR,hH0,hR0,add_zero]

end DufetelleMath.MathematicalFinance
