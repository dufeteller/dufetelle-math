/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.MainTheorems.HestonCalibratedWeakExistence

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
namespace LSV.Heston.Examples
noncomputable section

private def ratioParameters (ν : ℝ) (hν : 1 < ν) : CIRParameters where
  kappa := 1
  theta := ν/2
  xi := 1
  rho := 1/2
  kappa_pos := by norm_num
  theta_pos := by linarith
  xi_pos := by norm_num
  rho_bound := by norm_num
  feller := by norm_num; linarith

private theorem ratioParameters_nu (ν : ℝ) (hν : 1 < ν) :
    (ratioParameters ν hν).nu = ν := by
  simp [CIRParameters.nu,ratioParameters]
  ring

private def initialPoint : ProbabilityMeasure (ℝ×ℝ) :=
  ⟨Measure.dirac (0,1),inferInstance⟩

private def physicalRootAt (T δ r : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ) : Prop :=
  let κ := volume.restrict (Icc δ T)
  ∃ Gx Gy : ℝ×(ℝ×ℝ)→ℝ,
    MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
    MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧
    MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
    ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
      HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1)

/-- The CIR ratio 3/2 admits spatial root regularity at exponent 7/6. -/
example (A : LocalVariance) (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let P := ratioParameters (3/2) (by norm_num)
    ∃ S : HestonWeakSolution A P initialPoint,
      physicalRootAt A.T δ (7/6) S.analytic.pPhysical := by
  intro P
  obtain ⟨S,hS⟩ := heston_calibrated_weak_existence_point A P 0 1 (by norm_num)
  have he : P.nu = 3/2 := ratioParameters_nu _ _
  exact ⟨S,(hS δ hδ hδT).2 (7/6) (by norm_num) (by rw [he]; norm_num)⟩

/-- Uniformly exercise the statement as the CIR ratio approaches one
from above, using a regularity exponent strictly in the advertised range. -/
example (A : LocalVariance) (e δ : ℝ) (he : 0 < e) (hδ : 0 < δ) (hδT : δ < A.T) :
    let P := ratioParameters (1+e) (by linarith)
    ∃ S : HestonWeakSolution A P initialPoint,
      physicalRootAt A.T δ (1+e/(2*(2+e))) S.analytic.pPhysical := by
  intro P
  let r := 1+e/(2*(2+e))
  have hr : 1 < r := by
    exact lt_add_of_pos_right _ (div_pos he (by positivity))
  have hP : P.nu = 1+e := ratioParameters_nu _ _
  have den : 0 < 2+e := by linarith
  have heq : 2*P.nu/(1+P.nu) = 1+e/(2+e) := by
    rw [hP]
    field_simp <;> ring
  have hrP : r < 2*P.nu/(1+P.nu) := by
    rw [heq]
    exact add_lt_add_right (div_lt_div_of_pos_left he den (by linarith)) 1
  obtain ⟨S,hS⟩ := heston_calibrated_weak_existence_point A P 0 1 (by norm_num)
  exact ⟨S,(hS δ hδ hδT).2 r hr hrP⟩

end
end LSV.Heston.Examples
