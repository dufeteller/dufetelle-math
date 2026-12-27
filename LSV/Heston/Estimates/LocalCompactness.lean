/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ConditionalCenteredRootEstimate
import LSV.WeakTorusEntropyCoercivity
import Mathlib.Tactic

/-! Endpoint r=1 of the existing centered score estimates.
This lemma is for a spatial slice of a fixed periodic density. Its
integrability premises are supplied by the already constructed fields. -/
open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.HestonPreparation

noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem raw_price_L1_slice
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p σ w : X × Y → ℝ) (q S m : X → ℝ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z)
    (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hmass : ∀ᵐ x ∂μ, (∫ y,p (x,y) ∂ν)=q x)
    (hσp : Integrable (fun z=>σ z*p z) (μ.prod ν))
    (hmean : ∀ᵐ x ∂μ,(∫ y,σ (x,y)*p (x,y) ∂ν)=q x*S x)
    (hσ1 : Integrable (fun z=>|σ z| * p z) (μ.prod ν))
    (hS : Integrable (fun x=>q x*|S x|) μ)
    (hw : ∀ᵐ z ∂μ.prod ν,0<w z)
    (hE : Integrable (fun z=>p z*w z*(σ z-m z.1)^2) (μ.prod ν))
    (hM : Integrable (fun z=>p z*(w z)^(-(1:ℝ))) (μ.prod ν)) :
    (∫ z,|σ z| * p z ∂μ.prod ν) ≤
      3*((∫ x,q x*|S x| ∂μ)+2*
        (∫ z,p z*w z*(σ z-m z.1)^2 ∂μ.prod ν)^((1:ℝ)/2)*
        (∫ z,p z*(w z)^(-(1:ℝ)) ∂μ.prod ν)^((1:ℝ)/2)) := by
  have hcenter := weighted_centered_score_integral_bound ν μ p w
    (fun z=>σ z-m z.1) 1 (by norm_num) (by norm_num) hp0 hw hE
    (by simpa only [show (-(1/(2-1)):ℝ) = -1 by norm_num] using hM)
  have hc : Integrable (fun z=>|σ z-m z.1| * p z) (μ.prod ν) := by
    simpa only [Real.rpow_one] using hcenter.1
  have hraw := centered_raw_score_integral_bound ν μ p σ q S m 1 (by norm_num)
    hp hp0 hq hmass hσp hmean
    (by simpa only [Real.rpow_one] using hσ1)
    (by simpa only [Real.rpow_one] using hc)
    (by simpa only [Real.rpow_one] using hS)
  have hbound := hcenter.2
  norm_num [Real.rpow_one] at hraw hbound
  linarith only [hraw,hbound]

-- Final scalar step in transfer of a mollification bound. No new subsequence.
theorem transfer_mollification_error (a : ℕ → ℝ) (e C : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, e ≤ 2*a n+C) : e ≤ C := by
  have ht := (ha.const_mul (2:ℝ)).add_const C
  have hh := ge_of_tendsto ht h
  simpa only [mul_zero,zero_add] using hh

end
end LSV.HestonPreparation
