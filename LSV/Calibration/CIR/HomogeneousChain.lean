/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousExtension
import LSV.Calibration.CIR.HomogeneousEuler
import LSV.Calibration.CIR.HomogeneousBudget

/-!
# Lemma 4 of the CIR paper for any finite family of dyadic scales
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


open Chain.Many (project extend)

def adjoinScale (j : Option ι) := j.elim 0 s

theorem contract_adjoin (h : Homogeneous φ) (hz : U.Values z) (g : ℕ → Field) :
    dot (U.massCoefficient (adjoinScale s) (extend φ)) (g ∘ adjoinScale s) z =
      dot (U.massCoefficient s φ) (g ∘ s) z ∧
    dot (U.massSlope (adjoinScale s) (extend φ)) (g ∘ adjoinScale s) z =
      dot (U.massSlope s φ) (g ∘ s) z := by
  have hp : ∀ i, 0 < U.ratioVector (adjoinScale s) z i := fun i => U.ratio_pos _ hz
  constructor
  · simp only [dot,Fintype.sum_option,massCoefficient,h.extended_partial hp,Option.elim_none,
      Option.elim_some,zero_mul,zero_add]
    rfl
  · simp only [dot,Fintype.sum_option,massSlope,h.extended_slope hp,Option.elim_none,
      Option.elim_some,zero_mul,zero_add]
    rfl

/-- Distributional identity (53) on interior test cylinders. The coefficient is
the partial derivative at the original masses a.e. by `actual_coefficients`.
Its spatial derivative is represented by `massSlope` by `mass_witness`. -/
theorem lemma_four (H : Interior D c d)
    (hj : Integrable (fun z => U.J z^2 / U.S first z) U.law)
    {ψ η χ : Field} (T : Pulse c d K L ψ η χ) (h : Homogeneous φ) :
    let A := U.massCoefficient s φ
    let W := U.massSlope s φ
    let a := Chain.tested ψ η χ (φ ∘ U.pricesVector s) (dot A (U.densityFlow ∘ s))
      (correction A W (U.densityFlow ∘ s) (U.densitySource ∘ s))
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  intro A W a
  let r := adjoinScale s
  let B := U.massCoefficient r (extend φ)
  let V := U.massSlope r (extend φ)
  obtain ⟨hi,he⟩ := U.with_reference r (o := none) rfl H (U.burden_of_flux hj) T h.extended
  have ha : Chain.tested ψ η χ (extend φ ∘ U.pricesVector r) (dot B (U.densityFlow ∘ r))
      (correction B V (U.densityFlow ∘ r) (U.densitySource ∘ r)) =ᵐ[area c d] a := by
    filter_upwards [U.local_ae H U.paid_values] with z hz
    simp only [a,Chain.tested,correction,B,V,r,(U.contract_adjoin s h hz U.densityFlow).1,
      (U.contract_adjoin s h hz U.densityFlow).2,(U.contract_adjoin s h hz U.densitySource).1]
    rfl
  exact ⟨hi.congr ha,(integral_congr_ae ha.symm).trans he⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
