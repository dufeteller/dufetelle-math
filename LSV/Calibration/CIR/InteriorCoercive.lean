/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorVertical

/-!
# Spatial estimate for a primitive with vanishing horizontal flux at both ends
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

abbrev Field := ℝ × ℝ → ℝ
abbrev region (R : ℝ) := (space R).prod (space R)


variable {U V A X W : Field}

theorem finite_region (h : Continuous U) : Integrable U (region R) := by
  rw [region,space,Measure.prod_restrict]
  exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem horizontal (hR : 0 ≤ R) (hU : Continuous U) (hV : Continuous V)
    (hA : Continuous A) (hX : Continuous X)
    (du : ∀ x y, HasDerivAt (fun s => U (s,y)) (-A (x,y)) x)
    (dv : ∀ x y, HasDerivAt (fun s => V (s,y)) (X (x,y)) x)
    (hl : ∀ y, V (-R,y) = 0) (hr : ∀ y, V (R,y) = 0) :
    (∫ z, U z*X z ∂region R) = ∫ z, A z*V z ∂region R := by
  erw [integral_prod_symm _ (finite_region (hU.mul hX)),
    integral_prod_symm _ (finite_region (hA.mul hV))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he := parts (u := fun x => V (x,y)) (v := fun x => U (x,y))
    (f := fun x => X (x,y)) (g := fun x => -A (x,y))
    hR (hX.comp (continuous_id.prodMk continuous_const))
    (hA.comp (continuous_id.prodMk continuous_const)).neg
    (fun x => dv x y) (fun x => du x y) (hl y) (hr y)
  simp only [mul_neg,integral_neg,neg_inj] at he
  simpa only [Pi.mul_apply,mul_comm] using he.symm

def priceCost (R c K : ℝ) := ∫ _ : ℝ, allowance R c K ∂space R

theorem coercive (hR : 0 ≤ R) (hU : Continuous U) (hV : Continuous V)
    (hA : Continuous A) (hX : Continuous X) (hW : Continuous W)
    (du : ∀ x y, HasDerivAt (fun s => U (s,y)) (-A (x,y)) x)
    (dv : ∀ x y, HasDerivAt (fun s => V (s,y)) (X (x,y)) x)
    (hl : ∀ y, V (-R,y) = 0) (hr : ∀ y, V (R,y) = 0)
    (hy : ∀ x, (∫ y, U (x,y)*(W (x,y)+X (x,y)) ∂space R) ≤
      (1-c)*(∫ y, A (x,y)*V (x,y) ∂space R) + allowance R c K) :
    (∫ z, U z*W z ∂region R) + c*(∫ z, A z*V z ∂region R) ≤ priceCost R c K := by
  have ha := horizontal hR hU hV hA hX du dv hl hr
  have hb : (∫ z, U z*(W z+X z) ∂region R) ≤
      (1-c)*(∫ z, A z*V z ∂region R) + priceCost R c K := by
    have h₀ : Integrable (fun z => U z*(W z+X z)) (region R) :=
      finite_region (hU.mul (hW.add hX))
    have h₁ : Integrable (fun z => A z*V z) (region R) := finite_region (hA.mul hV)
    rw [integral_prod _ h₀,integral_prod _ h₁,priceCost,← integral_const_mul,
      ← integral_add (h₁.integral_prod_left.const_mul _) (integrable_const _)]
    exact integral_mono h₀.integral_prod_left
      ((h₁.integral_prod_left.const_mul _).add (integrable_const _)) hy
  simp_rw [mul_add] at hb
  erw [integral_add (finite_region (hU.mul hW)) (finite_region (hU.mul hX))] at hb
  simp only [Pi.mul_apply] at hb
  linarith only [ha,hb]

end InteriorDensity


end
end LSV.Calibration.CIR
