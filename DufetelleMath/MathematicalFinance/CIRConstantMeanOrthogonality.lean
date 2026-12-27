/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMeanProjector
import DufetelleMath.MathematicalFinance.CIRCenteredTimeEnergy
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction
import Foundations.Analysis.FixedPivotEmbedding

/-! The factor-constant lift and its light-pivot orthogonality. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The value coordinate of the constant lift is the original spatial
marginal replicated in factor. -/
theorem cirClosedConstantMeanLift_state_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph_component ν rate μ 0 (cirClosedConstantMeanLift hν hr j heavy u) =ᵐ[μ]
      fun z => cirClosedEnergyMarginal hν hr j heavy u z.1 := by
  intro μ
  let P := cirClosedConstantMeanLift hν hr j heavy u
  let S := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 0
  filter_upwards [S.coeFn_compLpL P.val,cirClosedConstantMeanLift_ae hν hr j heavy u]
    with z h₀ h₁
  change S.compLpL 2 μ P.val z = _ at h₀ ⊢
  change P.val z = _ at h₁
  rw [h₀,h₁]
  rfl

/-- The constant lift preserves the gamma marginal. -/
theorem cirClosedConstantMeanLift_marginal {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyMarginal hν hr j heavy (cirClosedConstantMeanLift hν hr j heavy u) =
      cirClosedEnergyMarginal hν hr j heavy u := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let μ := cirEnergyMeasure ν rate j heavy
  let M := cirClosedEnergyMarginal hν hr j heavy
  let P := cirClosedConstantMeanLift hν hr j heavy u
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hAC : w.prod γ ≪ μ := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  have he := Measure.ae_ae_of_ae_prod (hAC.ae_eq (cirClosedConstantMeanLift_state_ae hν hr j heavy u))
  apply Lp.ext
  filter_upwards [cirClosedEnergyMarginal_ae hν hr j heavy P,he] with x hx hy
  change M P x = _ at hx
  change M P x = M u x
  rw [hx, integral_congr_ae hy]
  simp [γ,M]

/-- The lift vanishes on a zero-marginal state. -/
theorem cirClosedConstantMeanLift_eq_zero {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (hM : cirClosedEnergyMarginal hν hr j heavy u = 0) : cirClosedConstantMeanLift hν hr j heavy u = 0 := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let τ := γ.withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  have : IsFiniteMeasure τ := cirFactorEnergyMeasure_finite hν hr heavy
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  rw [map_zero]
  apply Lp.ext
  have he := cirClosedConstantMeanLift_state_ae hν hr j heavy u
  rw [hM] at he
  have hz := (Measure.quasiMeasurePreserving_fst (μ := w) (ν := τ)).ae_eq_comp (Lp.coeFn_zero ℝ 2 w)
  exact he.trans (hz.trans (Lp.coeFn_zero ℝ 2 μ).symm)

/-- Subtract the constant lift to project onto the closed graph with zero
original gamma marginal. -/
noncomputable def cirClosedConstantCenter {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirCenteredGraphSubmodule hν hr j heavy := by
  let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
  let C := ContinuousLinearMap.id ℝ V-cirClosedConstantMeanLift hν hr j heavy
  refine C.codRestrict _ fun u => ?_
  change cirClosedEnergyMarginal hν hr j heavy (u-cirClosedConstantMeanLift hν hr j heavy u) = 0
  rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]

/-- In the light pivot, the factor-constant range is orthogonal to the
zero-original-marginal graph. -/
theorem cirClosedConstantMeanLift_light_pivot_orthogonal {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
    let S := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0
    hilbertPivotMass S u (cirClosedConstantMeanLift hν hr j false v) = 0 := by
  intro S
  let μ := cirEnergyMeasure ν rate j false
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let M := cirClosedEnergyMarginal hν hr j false
  let P := cirClosedConstantMeanLift hν hr j false v
  let f (z : ℝ × ℝ) := S u z*M v z.1
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  have ef : (fun z => S u z*S P z) =ᵐ[μ] f := by
    filter_upwards [cirClosedConstantMeanLift_state_ae hν hr j false v] with z hz
    change S P z = M v z.1 at hz
    rw [hz]
  have iF : Integrable f μ := ((Lp.memLp (S u)).integrable_mul (Lp.memLp (S P))).congr ef
  have iP : Integrable f (w.prod γ) := hμ ▸ iF
  rw [hilbertPivotMass_apply,L2.inner_def]
  simp only [Real.inner_apply]
  change (∫ z, S u z*S P z ∂μ) = 0
  rw [integral_congr_ae ef,hμ,integral_prod f iP]
  have hE := cirClosedEnergyMarginal_ae hν hr j false u
  change M u =ᵐ[w] fun x => ∫ y, S u (x,y) ∂γ at hE
  rw [show M u = 0 from hu] at hE
  have hz : ∀ᵐ x ∂w, (∫ y, S u (x,y) ∂γ) = 0 :=
    hE.symm.trans (Lp.coeFn_zero ℝ 2 w)
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂w := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      change (∫ y, S u (x,y)*M v x ∂γ) = 0
      rw [integral_mul_const,hx,zero_mul]
    _ = 0 := integral_zero _ _

end DufetelleMath.MathematicalFinance
