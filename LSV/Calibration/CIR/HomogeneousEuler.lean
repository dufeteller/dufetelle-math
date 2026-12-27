/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousProducts

/-!
# Euler contraction at the original price densities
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


def pricesVector (z : ℝ × ℝ) (i : ι) := U.densityMass (s i) z

omit [Fintype ι] [DecidableEq ι] in
theorem prices_rescale (hz : U.Values z) :
    U.pricesVector s z = (U.F.q.q z*U.ℒ z) • U.ratioVector s z := by
  funext i
  simp only [pricesVector,densityMass,U.layer_ratio (s i) hz,Pi.smul_apply,smul_eq_mul,ratioVector]
  ring

theorem actual_coefficients (H : Interior D c d) (h : Homogeneous φ) :
    ∀ᵐ z ∂area c d, (∀ i, 0 < U.pricesVector s z i) ∧
      (∀ i, partialAt φ i (U.pricesVector s z) = U.massCoefficient s φ i z) ∧
      dot (U.massCoefficient s φ) (U.densityMass ∘ s) z = φ (U.pricesVector s z) := by
  filter_upwards [U.local_ae H U.paid_values,ae_mono H.plane (Fisher.dates D.T)] with z hz ht
  have hr := mul_pos (U.F.q.positive _ ht z.2) (U.ℒ_bounds hz.fibre).1
  have hp : ∀ i, 0 < U.ratioVector s z i := fun i => U.ratio_pos _ hz
  refine ⟨?_,?_,?_⟩
  · rw [U.prices_rescale s hz]
    exact fun i => mul_pos hr (hp i)
  · rw [U.prices_rescale s hz]
    exact fun i => h.rescale hp hr (basis i)
  change ∑ i, fderiv ℝ φ (U.ratioVector s z) (basis i)*U.pricesVector s z i = _
  rw [← Chain.Many.expand,U.prices_rescale s hz,map_smul,h.euler hp,h.scale _ hp _ hr,smul_eq_mul]

theorem with_reference (ho : s o = 0) (H : Interior D c d) (hw : Integrable U.burden U.law)
    {ψ η χ : Field} (T : Pulse c d K L ψ η χ) (h : Homogeneous φ) :
    let A := U.massCoefficient s φ
    let W := U.massSlope s φ
    let a := Chain.tested ψ η χ (φ ∘ U.pricesVector s) (dot A (U.densityFlow ∘ s))
      (correction A W (U.densityFlow ∘ s) (U.densitySource ∘ s))
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  obtain ⟨M,hs⟩ := h.law o (b:=fun j => cap P (s j)) (a:=fun _ => 1/3) (fun _ => by norm_num)
  obtain ⟨hi,he⟩ := U.mass_balance s ho H hw T hs (Chain.Many.partial_meas φ)
    (mass_smooth s h) (U.mass_witness s H hw h) (U.homogeneous_costs s H hw h)
  intro A W a
  have ha : Chain.tested ψ η χ (dot A (U.densityMass ∘ s)) (dot A (U.densityFlow ∘ s))
      (correction A W (U.densityFlow ∘ s) (U.densitySource ∘ s)) =ᵐ[area c d] a := by
    filter_upwards [U.actual_coefficients s H h] with z hz
    simp only [a,Chain.tested,Function.comp_apply,A,hz.2.2]
  exact ⟨hi.congr ha,(integral_congr_ae ha.symm).trans he⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
