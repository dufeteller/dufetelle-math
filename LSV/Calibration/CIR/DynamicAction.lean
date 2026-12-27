/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicProduct

/-!
# Testing the individual bins with the explicit localized density, flux and source
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}


def primary (ψ η χ : Field) := component ψ η χ (U.α n i) (U.dα n i)
  (U.densityMass n) (U.densityFlow n) (U.densitySource n)

def secondary (ψ η χ : Field) := component ψ η χ (U.γ n i) (U.dγ n i)
  (U.densityMass 0) (U.densityFlow 0) (U.densitySource 0)

def localized (ψ η χ : Field) (z : ℝ × ℝ) :=
  U.F.q.q z*tested ψ η χ (U.piece n i) (U.localizedFlow n i) (U.localizedSource n i) z

theorem localized_eq (hz : U.Values z) :
    U.localized n i ψ η χ z = U.primary n i ψ η χ z + U.secondary n i ψ η χ z := by
  dsimp only [localized,tested,primary,secondary,component,densityMass,densityFlow,
    densitySource,localizedFlow,localizedSource,dα,dγ,piece]
  rw [U.layer_zero,U.layer_ratio n hz]
  unfold α γ Chain.first Chain.second
  ring

theorem localized_action (H : Interior D c d) (hw : Integrable U.burden U.law)
    (T : Pulse c d K L ψ η χ) :
    Integrable (U.localized n i ψ η χ) (area c d) ∧
    (∫ z, U.localized n i ψ η χ z ∂area c d) = 0 := by
  obtain ⟨ha,hb⟩ := U.witness n i H hw
  obtain ⟨ma,mb,mc⟩ := U.fields_meas n i
  have md : Measurable (U.dα n i) := mc.mul (U.dLog_meas n)
  have me : Measurable (U.dγ n i) := (U.ratio_meas n).neg.mul md
  obtain ⟨h₁,h₂⟩ := U.coefficient_products n i hw
  have hi := ha.evaluate T
    (U.weighted_product H ma (U.layer_meas n) (U.coefficient_integrable n i (U.layer_paid n)).1)
    (U.weighted_product H ma (U.flow_meas n) (U.coefficient_integrable n i (U.flow_int n hw)).1)
    (U.weighted_product H ma (U.reaction_meas n)
      (U.coefficient_integrable n i (U.reaction_int n hw)).1)
    (U.weighted_product H md (U.flow_meas n) h₁)
  have hj := hb.evaluate T
    (U.weighted_product H mb (U.layer_meas 0) (U.coefficient_integrable n i (U.layer_paid 0)).2.1)
    (U.weighted_product H mb (U.flow_meas 0) (U.coefficient_integrable n i (U.flow_int 0 hw)).2.1)
    (U.weighted_product H mb (U.reaction_meas 0)
      (U.coefficient_integrable n i (U.reaction_int 0 hw)).2.1)
    (U.weighted_product H me (U.flow_meas 0) h₂)
  have he : U.localized n i ψ η χ =ᵐ[area c d] fun z =>
      U.primary n i ψ η χ z + U.secondary n i ψ η χ z :=
    (U.local_ae H U.paid_values).mono fun _ hz => U.localized_eq n i hz
  refine ⟨(hi.1.fun_add hj.1).congr he.symm,?_⟩
  have hx := U.chain_seven n H hw T.pos (Bin.smooth i) T.dt T.test T.time
  erw [integral_congr_ae he,integral_add hi.1 hj.1]
  erw [hi.2,hj.2] at hx
  exact hx

end Quadratic.Construction
end
end LSV.Calibration.CIR
