/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.OneFixingMarket
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! A density and fourth-moment certificate for a put derivative's kink. -/

open MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The derivative of the put payoff in log return, represented off
the strike by its smooth values on the two sides. -/
noncomputable def putLogSlope (k x : ℝ) : ℝ :=
  if x < k then -Real.exp x else 0

/-- The selected slope is the derivative of the put payoff outside
the strike. -/
theorem hasDerivAt_putPayoff_exp_off_strike {K x : ℝ} (hK : 0 < K) (hx : x ≠ Real.log K) :
    HasDerivAt (fun z => putPayoff K (Real.exp z)) (putLogSlope (Real.log K) x) x := by
  by_cases h : x < Real.log K
  · have hh : ∀ᶠ z in nhds x, z < Real.log K := Iio_mem_nhds h
    rw [putLogSlope,ite_eq_left h]
    refine ((Real.hasDerivAt_exp x).const_sub K).congr_of_eventuallyEq ?_
    filter_upwards [hh] with z hz
    have hz' : Real.exp z < K := by
      rw [← Real.exp_log hK]
      exact Real.exp_lt_exp.mpr hz
    exact max_eq_left (sub_nonneg.mpr hz'.le)
  · have h' : Real.log K < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx)
    have hh : ∀ᶠ z in nhds x, Real.log K < z := Ioi_mem_nhds h'
    rw [putLogSlope,ite_eq_right h]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hh] with z hz
    have hz' : K < Real.exp z := by
      rw [← Real.exp_log hK]
      exact Real.exp_lt_exp.mpr hz
    exact max_eq_right (sub_nonpos.mpr hz'.le)

/-- The intervals of smoothness are separated by a single crossing event. -/
abbrev putKinkCrossing (k x y : ℝ) : Prop :=
  (x < k ∧ k ≤ y) ∨ (y < k ∧ k ≤ x)

theorem abs_putLogSlope_sub_le (k x y : ℝ) :
    |putLogSlope k x-putLogSlope k y| ≤
      Real.exp k*(|x-y|+if putKinkCrossing k x y then 1 else 0) := by
  classical
  have hb (z : ℝ) (hz : z ≤ k) : Real.exp z ≤ Real.exp k := Real.exp_le_exp.mpr hz
  have hLip : LipschitzOnWith ⟨Real.exp k,Real.exp_nonneg k⟩ Real.exp (Iic k) := by
    refine (convex_Iic k).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => (Real.hasDerivAt_exp z).hasDerivWithinAt) ?_
    intro z hz
    exact_mod_cast (show ‖Real.exp z‖ ≤ Real.exp k by
      rw [Real.norm_of_nonneg (Real.exp_nonneg z)]
      exact hb z hz)
  by_cases hx : x < k <;> by_cases hy : y < k
  · have hh := hLip.dist_le_mul x hx.le y hy.le
    have hc : ¬putKinkCrossing k x y := by
      exact fun h => h.elim (fun h => (not_le_of_gt hy) h.2) (fun h => (not_le_of_gt hx) h.2)
    rw [putLogSlope,putLogSlope,ite_eq_left hx,ite_eq_left hy,ite_eq_right hc,add_zero]
    rw [show -Real.exp x-(-Real.exp y) = -(Real.exp x-Real.exp y) by ring,abs_neg]
    change dist (Real.exp x) (Real.exp y) ≤ Real.exp k*dist x y at hh
    simpa only [Real.dist_eq] using hh
  · have hc : putKinkCrossing k x y := Or.inl ⟨hx,le_of_not_gt hy⟩
    rw [putLogSlope,putLogSlope,ite_eq_left hx,ite_eq_right hy,sub_zero,abs_neg,
      abs_of_nonneg (Real.exp_nonneg x),ite_eq_left hc]
    exact (hb x hx.le).trans (le_mul_of_one_le_right (Real.exp_nonneg k) (le_add_of_nonneg_left (abs_nonneg _)))
  · have hc : putKinkCrossing k x y := Or.inr ⟨hy,le_of_not_gt hx⟩
    rw [putLogSlope,putLogSlope,ite_eq_right hx,ite_eq_left hy,zero_sub,neg_neg,
      abs_of_nonneg (Real.exp_nonneg y),ite_eq_left hc]
    exact (hb y hy.le).trans (le_mul_of_one_le_right (Real.exp_nonneg k) (le_add_of_nonneg_left (abs_nonneg _)))
  · have hc : ¬putKinkCrossing k x y := fun h =>
      h.elim (fun h => hx h.1) (fun h => hy h.1)
    rw [putLogSlope,putLogSlope,ite_eq_right hx,ite_eq_right hy,sub_self,abs_zero,ite_eq_right hc,add_zero]
    positivity

/-- A crossing can only occur when the reference is in the strike band
or the change exceeds the band radius. -/
theorem putKinkCrossing_subset_band_or_large_move {Ω : Type*} (X Y : Ω → ℝ)
    (k v : ℝ) :
    {ω | putKinkCrossing k (X ω) (Y ω)} ⊆
      {ω | |X ω-k| ≤ v} ∪ {ω | v < |Y ω-X ω|} := by
  intro ω hω
  by_contra h
  have hb : v < |X ω-k| := lt_of_not_ge fun he => h (Or.inl he)
  have hd : |Y ω-X ω| ≤ v := le_of_not_gt fun he => h (Or.inr he)
  rcases hω with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.le.trans hy))] at hd
    linarith only [hb,hd,hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr (hy.le.trans hx))] at hd
    linarith only [hb,hd,hy]

/-- Fourth-moment control of a return perturbation and a density bound
on the strike band give the sum of the two error terms in the crossing
probability. -/
theorem measure_putKinkCrossing_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (k : ℝ) {v B D : ℝ} (hv : 0 < v)
    (hBand : μ {ω | |X ω-k| ≤ v} ≤ ENNReal.ofReal (2*D*v))
    (hFourth : (∫⁻ ω, ENNReal.ofReal (|Y ω-X ω|^4) ∂μ) ≤ ENNReal.ofReal (B^4)) :
    μ {ω | putKinkCrossing k (X ω) (Y ω)} ≤
      ENNReal.ofReal (2*D*v)+ENNReal.ofReal ((B/v)^4) := by
  let f := fun ω => ENNReal.ofReal (|Y ω-X ω|^4)
  have hf : Measurable f :=
    (((continuous_abs.measurable.comp (hY.sub hX)).pow_const 4).ennreal_ofReal)
  have hThreshold : ENNReal.ofReal (v^4) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let A := {ω | |X ω-k| ≤ v}
  let S := {ω | v < |Y ω-X ω|}
  have hS : μ S ≤ ENNReal.ofReal ((B/v)^4) := by
    have hs : S ⊆ {ω | ENNReal.ofReal (v^4) ≤ f ω} := by
      intro ω h
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hv.le h.le 4)
    refine (measure_mono hs).trans ((meas_ge_le_lintegral_div hf.aemeasurable hThreshold
      ENNReal.ofReal_ne_top).trans ?_)
    rw [div_eq_mul_inv,div_pow,ENNReal.ofReal_div_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right hFourth zero_le
  exact ((measure_mono (putKinkCrossing_subset_band_or_large_move X Y k v)).trans
    (measure_union_le A S)).trans (add_le_add hBand hS)

end DufetelleMath.MathematicalFinance
