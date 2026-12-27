/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousFactors

/-!
# Integrability for arbitrary homogeneous coefficients and their flux products
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open scoped ContDiff
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ}
open Chain (area spanTime Pulse)
open Chain.Many (dot correction Homogeneous partialAt)
open Truncated.Expr (basis)
variable {c d K L : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) {o : ι}
  {φ : (ι → ℝ) → ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem ratio_product {g : Field} {u : (ι → ℝ) → ℝ} (hi : Integrable g U.law)
    (hu : Measurable u) (hc : ContinuousOn u (Icc (fun _ => 1/3) (fun j => cap P (s j)))) :
    Integrable (fun z => u (U.ratioVector s z)*g z) U.law := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply hi.bdd_mul (hu.comp (U.ratio_vector_meas s)).aestronglyMeasurable (c := A)
  filter_upwards [U.paid_values] with z hz
  exact hA _ ⟨fun i => (U.ratio_bounds (s i) hz).1,fun i => (U.ratio_bounds (s i) hz).2⟩

theorem mass_product (h : Homogeneous φ) (i : ι) {g : Field} (hi : Integrable g U.law) :
    Integrable (fun z => U.massCoefficient s φ i z*g z) U.law :=
  U.ratio_product s hi (Chain.Many.partial_meas φ i) (mass_smooth s h i).continuousOn

theorem slope_product (hw : Integrable U.burden U.law) (h : Homogeneous φ) (i j : ι) :
    Integrable (fun z => U.massSlope s φ i z*U.flow (s j) z) U.law := by
  let α := partialAt φ i
  let u := fun (k : ι) (p : ι → ℝ) => partialAt α k p*p k
  have hh (k : ι) : ContinuousOn (u k) (Icc (fun _ => 1/3) (fun j => cap P (s j))) := by
    intro p hp
    have hc : ContDiffAt ℝ 1 α p := h.partial_smooth
      (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (hp.1 j)) i
    exact ((hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      |>.mul (continuous_apply k).continuousAt).continuousWithinAt
  have hu (k : ι) : Measurable (u k) :=
    (Chain.Many.partial_meas α k).mul (measurable_pi_apply k)
  have he (k : ι) := U.ratio_product s
    (U.product_integrable (s k) (s j) hw) (hu k) (hh k)
  refine (integrable_finsetSum Finset.univ fun k _ => he k).congr (ae_of_all _ fun z => ?_)
  change ∑ k, u k (U.ratioVector s z)*(U.dLog (s k) z*U.flow (s j) z) =
    U.massSlope s φ i z * U.flow (s j) z
  rw [massSlope,Chain.Many.expand,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [u,partialAt,α,ratioTangent,ratioVector]
  ring

theorem homogeneous_costs (H : Interior D c d) (hw : Integrable U.burden U.law)
    (h : Homogeneous φ) (i : ι) :
    Integrable (fun z => U.massCoefficient s φ i z*U.densityMass (s i) z) (area c d) ∧
    Integrable (fun z => U.massCoefficient s φ i z*U.densityFlow (s i) z) (area c d) ∧
    Integrable (fun z => U.massCoefficient s φ i z*U.densitySource (s i) z) (area c d) ∧
    Integrable (fun z => U.massSlope s φ i z*U.densityFlow (s i) z) (area c d) :=
  ⟨U.weighted_product H (U.mass_coefficient_meas s i) (U.layer_meas _)
      (U.mass_product s h i (U.layer_paid _)),
    U.weighted_product H (U.mass_coefficient_meas s i) (U.flow_meas _)
      (U.mass_product s h i (U.flow_int _ hw)),
    U.weighted_product H (U.mass_coefficient_meas s i) (U.reaction_meas _)
      (U.mass_product s h i (U.reaction_int _ hw)),
    U.weighted_product H (U.mass_slope_meas s i) (U.flow_meas _)
      (U.slope_product s hw h i i)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
