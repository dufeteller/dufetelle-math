/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.OneFixingMarket
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Affine displacement and the displacement derivatives of the put. -/

open MeasureTheory Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A displacement with slope (1-d>0) preserves the event defining
the forward-start digital, including its strict endpoint convention. -/
theorem displacedSpot_lt_iff {d x y : ℝ} (hd : d < 1) :
    d+(1-d)*x < d+(1-d)*y ↔ x < y := by
  rw [add_lt_add_iff_left]
  exact mul_lt_mul_iff_right₀ (sub_pos.mpr hd)

/-- A displaced put is the original put at the rescaled strike,
multiplied by the physical scale. -/
theorem putPayoff_displaced_eq {d : ℝ} (hd : d < 1) (K u : ℝ) :
    putPayoff K (d+(1-d)*u) = (1-d)*putPayoff ((K-d)/(1-d)) u := by
  have h := sub_pos.mpr hd
  unfold putPayoff
  rw [mul_max_of_nonneg _ _ h.le,mul_zero]
  congr 1
  field_simp [h.ne']
  ring

private theorem hasDerivAt_const_sub_displacement (a x : ℝ) :
    HasDerivAt (fun z => a-z) (-1) x := by
  convert (hasDerivAt_const x a).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num

/-- Derivative of the strike transformation as the displacement moves. -/
theorem hasDerivAt_displacedStrike (K : ℝ) {d : ℝ} (hd : d ≠ 1) :
    HasDerivAt (fun z => (K-z)/(1-z)) ((K-1)/(1-d)^2) d := by
  have h : 1-d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  convert (hasDerivAt_const_sub_displacement K d).div (hasDerivAt_const_sub_displacement 1 d) h using 1
  ring

/-- The first displaced-price derivative in terms of the strike-price
derivative of the original put. -/
theorem hasDerivAt_displaced_put_price (P : ℝ → ℝ) (K : ℝ) {d v : ℝ} (hd : d < 1)
    (hP : HasDerivAt P v ((K-d)/(1-d))) :
    HasDerivAt (fun z => (1-z)*P ((K-z)/(1-z)))
      (-P ((K-d)/(1-d))+(K-1)/(1-d)*v) d := by
  have h := (hasDerivAt_const_sub_displacement 1 d).mul (hP.comp d (hasDerivAt_displacedStrike K hd.ne))
  convert h using 1
  · rfl
  · change -P ((K-d)/(1-d))+(K-1)/(1-d)*v =
      (-1)*P ((K-d)/(1-d))+(1-d)*(v*((K-1)/(1-d)^2))
    field_simp [(sub_pos.mpr hd).ne']

/-- The curvature in displacement is the original strike curvature
times ((K-1)^2/(1-d)^3). -/
theorem hasDerivAt_displaced_put_price_derivative
    (P P' : ℝ → ℝ) (K : ℝ) {d w : ℝ} (hd : d < 1)
    (hP : HasDerivAt P (P' ((K-d)/(1-d))) ((K-d)/(1-d)))
    (hP' : HasDerivAt P' w ((K-d)/(1-d))) :
    HasDerivAt (fun z => -P ((K-z)/(1-z))+(K-1)/(1-z)*P' ((K-z)/(1-z)))
      ((K-1)^2/(1-d)^3*w) d := by
  have hs := hasDerivAt_displacedStrike K hd.ne
  have hScale := (hasDerivAt_const d (K-1)).div (hasDerivAt_const_sub_displacement 1 d) (sub_pos.mpr hd).ne'
  convert ((hP.comp d hs).neg).add (hScale.mul (hP'.comp d hs)) using 1
  · rfl
  · simp only [Function.comp_apply,Pi.div_apply]
    field_simp [(sub_pos.mpr hd).ne']
    ring

/-- With the log-return density at the rescaled strike, the curvature
has the published denominator. -/
theorem displaced_put_curvature_log_density (p : ℝ → ℝ) {K d : ℝ}
    (hd : d < 1) (hK : d < K) :
    (K-1)^2/(1-d)^3*(p (Real.log ((K-d)/(1-d)))/((K-d)/(1-d))) =
      (K-1)^2/((1-d)^2*(K-d))*p (Real.log ((K-d)/(1-d))) := by
  field_simp [(sub_pos.mpr hd).ne',(sub_pos.mpr hK).ne']

private theorem hasDerivAt_integral_affinePositivePart {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a b : Ω → ℝ) {x : ℝ}
    (ha : Measurable a) (hb : Measurable b) (hIa : Integrable a μ) (hIb : Integrable b μ)
    (hAtom : ∀ᵐ ω ∂μ, a ω+x*b ω ≠ 0) :
    HasDerivAt (fun z => ∫ ω, max (a ω+z*b ω) 0 ∂μ)
      (∫ ω in {ω | 0 < a ω+x*b ω}, b ω ∂μ) x := by
  let A (z : ℝ) (ω : Ω) := a ω+z*b ω
  let B : Set Ω := {ω | 0 < A x ω}
  have hA (z : ℝ) : Measurable (A z) := ha.add (measurable_const.mul hb)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hA x)
  rw [← integral_indicator hB]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := b)
    univ_mem ?_ ?_ (hb.indicator hB).aestronglyMeasurable ?_ hIb ?_).2
  · exact Eventually.of_forall fun z => ((hA z).max measurable_const).aestronglyMeasurable
  · exact (hIa.add (hIb.const_mul x)).pos_part
  · refine Eventually.of_forall fun ω => (lipschitzWith_iff_dist_le_mul.mpr ?_).lipschitzOnWith
    intro z w
    simp only [Real.dist_eq,Real.coe_nnabs]
    refine (abs_max_sub_max_le_max _ _ _ _).trans_eq ?_
    have he : a ω+z*b ω-(a ω+w*b ω) = (z-w)*b ω := by ring
    rw [he,sub_self,abs_zero,max_eq_left (abs_nonneg _),abs_mul,mul_comm]
  · filter_upwards [hAtom] with ω hω
    have hAff : HasDerivAt (fun z => A z ω) (b ω) x := by
      simpa only [A,id_eq,one_mul] using
        (((hasDerivAt_id x).mul_const (b ω)).const_add (a ω))
    by_cases h : 0 < A x ω
    · have hPos : ∀ᶠ z in 𝓝 x, 0 < A z ω :=
        continuousAt_const.eventually_lt hAff.continuousAt h
      rw [indicator_of_mem (show ω ∈ B from h)]
      refine hAff.congr_of_eventuallyEq ?_
      filter_upwards [hPos] with z hz
      exact max_eq_left hz.le
    · have hn : A x ω < 0 := lt_of_le_of_ne (le_of_not_gt h) hω
      have hNeg : ∀ᶠ z in 𝓝 x, A z ω < 0 :=
        hAff.continuousAt.eventually_lt continuousAt_const hn
      rw [indicator_of_notMem (show ω ∉ B from h)]
      refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hNeg] with z hz
      exact max_eq_right hz.le

/-- The expected physical put is differentiable in the displacement at an
atom-free strike. Its slope is the truncated first centered moment. -/
theorem hasDerivAt_integral_displaced_put {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ℝ) (K : ℝ) {d : ℝ}
    (hd : d < 1) (hU : Measurable U) (hI : Integrable U μ)
    (hAtom : ∀ᵐ ω ∂μ, U ω ≠ (K-d)/(1-d)) :
    HasDerivAt (fun z => ∫ ω, putPayoff K (z+(1-z)*U ω) ∂μ)
      (∫ ω in {ω | U ω < (K-d)/(1-d)}, U ω-1 ∂μ) d := by
  let a := fun ω => K-U ω
  let b := fun ω => U ω-1
  have he (z : ℝ) (ω : Ω) : a ω+z*b ω = K-(z+(1-z)*U ω) := by
    dsimp only [a,b]
    ring
  have hB : {ω | 0 < a ω+d*b ω} = {ω | U ω < (K-d)/(1-d)} := by
    ext ω
    simp only [mem_ofPred_eq,he]
    rw [lt_div_iff₀ (sub_pos.mpr hd)]
    constructor <;> intro hh <;> linarith only [hh]
  have hAtom' : ∀ᵐ ω ∂μ, a ω+d*b ω ≠ 0 := by
    filter_upwards [hAtom] with ω hω hEq
    apply hω
    rw [eq_div_iff (sub_pos.mpr hd).ne']
    rw [he] at hEq
    linarith only [hEq]
  convert hasDerivAt_integral_affinePositivePart μ a b
    (measurable_const.sub hU) (hU.sub_const 1)
    ((integrable_const K).sub hI) (hI.sub (integrable_const 1)) hAtom' using 1
  · funext z
    simp only [he,putPayoff]
  · rw [hB]

/-- The undisplaced put has strike derivative equal to the probability
of the strict digital event, provided the strike has no atom. -/
theorem hasDerivAt_integral_put_strike {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ℝ) (K : ℝ)
    (hU : Measurable U) (hI : Integrable U μ) (hAtom : ∀ᵐ ω ∂μ, U ω ≠ K) :
    HasDerivAt (fun z => ∫ ω, putPayoff z (U ω) ∂μ)
      (μ.real {ω | U ω < K}) K := by
  let a := fun ω => -U ω
  let b := fun _ : Ω => (1:ℝ)
  have he (z : ℝ) (ω : Ω) : a ω+z*b ω = z-U ω := by
    simp [a,b,sub_eq_neg_add]
  have hB : {ω | 0 < a ω+K*b ω} = {ω | U ω < K} := by
    ext ω
    simp only [mem_ofPred_eq,he,sub_pos]
  have hAtom' : ∀ᵐ ω ∂μ, a ω+K*b ω ≠ 0 := by
    filter_upwards [hAtom] with ω hω hEq
    exact hω (sub_eq_zero.mp (he K ω ▸ hEq)).symm
  convert hasDerivAt_integral_affinePositivePart μ a b
    hU.neg measurable_const hI.neg (integrable_const 1) hAtom' using 1
  · funext z
    simp only [he,putPayoff]
  · rw [hB]
    simp [b, integral_const]

end DufetelleMath.MathematicalFinance
