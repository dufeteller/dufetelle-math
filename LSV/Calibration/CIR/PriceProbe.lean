/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BiasedProbe
import LSV.Calibration.CIR.EntropyTest

/-!
# A compactly supported C¹ price current for both weights
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem testX_outside {x : ℝ} (hx : x ∉ A.supportSet) {y : ℝ} (hy : 0 < y) :
    A.testX (t,v,x) y = 0 := by
  have he : (fun r => A.testEntropy (t,v,r) y) =ᶠ[𝓝 x] fun _ => A.testEntropy (t,0,0) y := by
    filter_upwards [A.support_compact.isClosed.isOpen_compl.mem_nhds hx] with r hr
    simp only [testEntropy,logRatio,A.slice_outside t v hr]
  exact (A.test_dx (t,v,x) hy).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem testXX_outside {x : ℝ} (hx : x ∉ A.supportSet) {y : ℝ} (hy : 0 < y) :
    A.testXX (t,v,x) y = 0 := by
  have he : (fun r => A.testX (t,v,r) y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [A.support_compact.isClosed.isOpen_compl.mem_nhds hx] with r hr
    exact A.testX_outside t v hr hy
  exact (A.test_dxx (t,v,x) y).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem price_test_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ∀ y > 0,
      |A.testX (t,v,x) y| ≤ B ∧ |A.testXX (t,v,x) y| ≤ B := by
  have h (φ : ι → smoothCompactTests) (f : Inputs ι → ℝ) (hc : Continuous f) :
      ∃ B : ℝ, 0 < B ∧ ∀ x ∈ A.supportSet, ∀ y,
        |(jet φ (t,v,x) y - f (t,v,x))/t.val| ≤ B := by
    let R : Stage ι := ⟨A.P,A.U,φ⟩
    obtain ⟨K,hK⟩ := A.support_compact.exists_bound_of_continuousOn
      (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
    have ht : 0 < t.val := t.property
    refine ⟨(|R.cap v|+|K|+1)/t.val,by positivity,fun x hx y => ?_⟩
    rw [abs_div,abs_of_pos ht]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) ht.le
    have hj : |jet φ (t,v,x) y| ≤ R.cap v := R.bound v x y
    have hf : |f (t,v,x)| ≤ K := hK x hx
    linarith [le_abs_self K,le_abs_self (R.cap v)]
  obtain ⟨B,hB,h₁⟩ := h (V5.dx ∘ A.test) _ A.continuous_slopeX
  obtain ⟨C,hC,h₂⟩ := h (V5.dx ∘ V5.dx ∘ A.test) _ A.continuous_slopeXX
  refine ⟨B+C,by positivity,fun x y hy => ?_⟩
  by_cases hx : x ∈ A.supportSet
  · exact ⟨(h₁ x hx y).trans (le_add_of_nonneg_right hC.le),
      (h₂ x hx y).trans (le_add_of_nonneg_left hB.le)⟩
  rw [A.testX_outside t v hx hy,A.testXX_outside t v hx hy,abs_zero]
  exact ⟨by positivity,by positivity⟩

def priceProbe : Curve.Probe where
  f x y := y*A.testX (t,v,x) y
  d x y := y*A.testXX (t,v,x) y
  mf x := measurable_id.mul (((jet_measurable _ _).sub measurable_const).div_const _)
  md x := measurable_id.mul (((jet_measurable _ _).sub measurable_const).div_const _)
  derivative x y _ := (A.test_dxx (t,v,x) y).const_mul _
  bound := by
    obtain ⟨B,hB,h⟩ := A.price_test_bound t v
    refine ⟨B,hB,fun x y hy => ?_⟩
    rw [abs_mul,abs_mul,abs_of_pos hy]
    exact ⟨(mul_le_mul_of_nonneg_left (h x y hy).1 hy.le).trans (by linarith),
      (mul_le_mul_of_nonneg_left (h x y hy).2 hy.le).trans (by linarith)⟩

def current := (A.horizontal t v).quotient (A.priceProbe t v)

theorem current_compact : HasCompactSupport (A.current t v) := by
  apply HasCompactSupport.intro A.support_compact
  intro x hx
  have he : (A.horizontal t v).average (A.priceProbe t v) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [priceProbe,A.testX_outside t v hx hy,mul_zero,Pi.zero_apply]
  rw [current,Curve.quotient,he,zero_div]

theorem current_smooth : ContDiff ℝ 1 (A.current t v) := by
  have hl : Continuous (fun x => ((t,v,x) : Inputs ι)) := by fun_prop
  apply Curve.quotient_smooth
  · intro y _
    have hd : Continuous (fun x => A.dx v (x,y)) :=
      (A.dx v).property.1.continuous.comp (continuous_id.prodMk continuous_const)
    exact (hd.sub (A.continuous_slopeX.comp hl)).div_const (t.val*A.U.mode.w y)
  intro y _
  exact continuous_const.mul ((((jet_continuous (V5.dx ∘ V5.dx ∘ A.test) y).comp hl).sub
    (A.continuous_slopeXX.comp hl)).div_const t.val)

end Stage

end
end LSV.Calibration.CIR
