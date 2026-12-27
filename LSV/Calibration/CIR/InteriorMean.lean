/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeasurableZoom
import LSV.Calibration.V5.InteriorGradient

/-!
# Mean-square data control in the parabolic freezing argument
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

/-- Only the diffusion is controlled pointwise. -/
structure Regular (m M L : ℝ) (U : Flow) (A : Field) : Prop where
  positive : 0 < m
  lip_nonneg : 0 ≤ L
  measurable : Bdd A
  diffusion : ∀ z ∈ box 1, A z ∈ Icc m M
  lip : ∀ t ∈ time 1, ∀ x ∈ space 1, ∀ y ∈ space 1, |A (t,x)-A (t,y)| ≤ L*|x-y|

def data (U : Flow) (A : Field) : Field := fun z => |U.u z| + |U.error A z|

theorem data_bdd (U : Flow) (ha : Bdd A) : Bdd (data U A) := by
  have he := U.error_bdd ha
  obtain ⟨C,hC,hc⟩ := U.bu.bound
  obtain ⟨D,hD,hd⟩ := he.bound
  exact ⟨(continuous_abs.measurable.comp U.bu.meas).add (continuous_abs.measurable.comp he.meas),C+D,by positivity,fun w => by
    rw [data,abs_of_nonneg (by positivity)]
    exact add_le_add (hc _) (hd _)⟩

/-- Only windows no smaller than the requested one are used. -/
def Budget (f : Field) (z : Pt) (r B : ℝ) : Prop :=
  ∀ R ∈ Icc r (1/2:ℝ), localCost z R f ≤ 2*R^3*B^2

theorem Budget.mono (h : Budget f z r B) (hr : r ≤ R) : Budget f z R B :=
  fun _ hu => h _ ⟨hr.trans hu.1,hu.2⟩

theorem Budget.scaled (h : Budget f z r B) (hg : Bdd g) (hf : Bdd f)
    (hgf : ∀ w, |g w| ≤ f w) (hR : 0 < R) (hu : R ∈ Icc r (1/2:ℝ)) :
    energy 1 (g ∘ zoom z R) ≤ 2*B^2 := by
  have hi := on_compact hg.sq (rect_compact z R)
  have hj := on_compact hf.sq (rect_compact z R)
  have he : localCost z R g ≤ localCost z R f :=
    integral_mono hi hj (fun w => sq_le_sq.mpr ((hgf w).trans (le_abs_self _)))
  have hh := he.trans (h R hu)
  have hl := zoom_bdd z hR one_pos hg.sq
  rw [mul_one,show V5.Parabolic.cylinder 1 = box 1 by simp [V5.Parabolic.cylinder,box]] at hl
  change localCost z R g = R^3 * energy 1 (g ∘ zoom z R) at hl
  rw [hl] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) (pow_pos hR 3)

end InteriorLp

end
end LSV.Calibration.CIR
