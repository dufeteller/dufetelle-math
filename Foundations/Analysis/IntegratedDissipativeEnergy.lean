/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- An integrating factor transfers a differentiated energy inequality to
the initial trace while retaining the integral of the dissipative term. -/
theorem integrated_dissipative_energy {l r : ℝ} (hlr : l ≤ r)
    (E e D F : ℝ → ℝ) (a γ K : ℝ)
    (cE : ContinuousOn E (Icc l r)) (cD : Continuous D) (cF : Continuous F)
    (he : ∀ t ∈ Ioo l r, HasDerivAt E (e t) t)
    (hb : ∀ t ∈ Ioo l r, e t + γ * D t ≤ a * E t + K * F t) :
    ∀ t ∈ Icc l r,
      Real.exp (-a * (t - l)) * E t + γ * (∫ s in l..t, Real.exp (-a * (s - l)) * D s) ≤
        E l + K * ∫ s in l..t, Real.exp (-a * (s - l)) * F s := by
  let w (t : ℝ) := Real.exp (-a * (t - l))
  let I (t : ℝ) := w t * (γ * D t - K * F t)
  let Q (t : ℝ) := w t * E t + ∫ s in l..t, I s
  have cw : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have cI : Continuous I :=
    cw.mul ((continuous_const.mul cD).sub (continuous_const.mul cF))
  have cQ : ContinuousOn Q (Icc l r) := (cw.continuousOn.mul cE).add
    (intervalIntegral.differentiable_integral_of_continuous cI).continuous.continuousOn
  have hw (t : ℝ) : HasDerivAt w (w t * (-a)) t := by
    simpa only [w, Pi.sub_apply, id_eq, sub_zero, mul_one] using
      (((hasDerivAt_id t).sub (hasDerivAt_const t l)).const_mul (-a)).exp
  have hd (t : ℝ) (ht : t ∈ Ioo l r) :
      HasDerivAt Q (w t * (e t - a * E t + γ * D t - K * F t)) t := by
    have hI := integral_hasDerivAt_right (cI.intervalIntegrable l t)
      cI.aestronglyMeasurable.stronglyMeasurableAtFilter cI.continuousAt
    have h := ((hw t).mul (he t ht)).add hI
    have hEq : w t * (-a) * E t + w t * e t + I t =
        w t * (e t - a * E t + γ * D t - K * F t) := by
      dsimp only [I]
      ring
    rwa [hEq] at h
  have ant : AntitoneOn Q (Icc l r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l r) cQ ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      linarith only [hb t ht]
  intro t ht
  have H := ant ⟨le_rfl,hlr⟩ ht ht.1
  dsimp only [Q] at H
  have iD : IntervalIntegrable (fun s => w s * D s) volume l t := (cw.mul cD).intervalIntegrable _ _
  have iF : IntervalIntegrable (fun s => w s * F s) volume l t := (cw.mul cF).intervalIntegrable _ _
  have eI : I = fun s => γ * (w s * D s) - K * (w s * F s) := by
    funext s
    dsimp only [I]
    ring
  rw [eI, intervalIntegral.integral_sub (iD.const_mul _) (iF.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  have hw₀ : w l = 1 := by simp [w]
  have hQ₀ : w l * E l + ∫ s in l..l, γ * (w s * D s) - K * (w s * F s) = E l := by
    simp [hw₀]
  rw [hQ₀] at H
  change w t * E t + γ * (∫ s in l..t, w s * D s) ≤ E l + K * ∫ s in l..t, w s * F s
  linarith only [H]

/-- The dissipative estimate with its initial trace, in unweighted norms.
The forcing and dissipation only need to be continuous on the time interval. -/
theorem dissipative_energy_le {l r : ℝ} (hlr : l ≤ r)
    (E D F : ℝ → ℝ) {a γ K : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (cE : ContinuousOn E (Icc l r)) (cD : ContinuousOn D (Icc l r))
    (cF : ContinuousOn F (Icc l r))
    (nD : ∀ s ∈ Icc l r, 0 ≤ D s) (nF : ∀ s ∈ Icc l r, 0 ≤ F s)
    (hb : ∀ s ∈ Ioo l r, ∃ d, HasDerivAt E d s ∧ d + γ * D s ≤ a * E s + K * F s) :
    ∀ t ∈ Icc l r,
      E t + γ * (∫ s in l..t, D s) ≤ Real.exp (a * (t - l)) * (E l + K * ∫ s in l..t, F s) := by
  let clamp (s : ℝ) := max l (min s r)
  have cm (s : ℝ) : clamp s ∈ Icc l r :=
    ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩
  have ce {s : ℝ} (hs : s ∈ Icc l r) : clamp s = s := by
    simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  have cc : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have cd' : Continuous (D ∘ clamp) := cD.comp_continuous cc cm
  have cf' : Continuous (F ∘ clamp) := cF.comp_continuous cc cm
  have hderiv (s : ℝ) (hs : s ∈ Ioo l r) : HasDerivAt E (deriv E s) s := by
    obtain ⟨d,hd,_⟩ := hb s hs
    rwa [hd.deriv]
  have hbound (s : ℝ) (hs : s ∈ Ioo l r) :
      deriv E s + γ * (D ∘ clamp) s ≤ a * E s + K * (F ∘ clamp) s := by
    obtain ⟨d,hd,hd'⟩ := hb s hs
    simpa only [Function.comp_apply, ce ⟨hs.1.le, hs.2.le⟩, hd.deriv] using hd'
  intro t ht
  let w (s : ℝ) := Real.exp (-a * (s - l))
  have cw : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have H := integrated_dissipative_energy hlr E (deriv E) (D ∘ clamp) (F ∘ clamp) a γ K
    cE cd' cf' hderiv hbound t ht
  have hsub : Icc l t ⊆ Icc l r := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have wwD : (∫ s in l..t, w t * D s) ≤ ∫ s in l..t, w s * (D ∘ clamp) s := by
    apply integral_mono_on ht.1
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le ht.1]
      exact continuousOn_const.mul (cD.mono hsub)
    · exact (cw.mul cd').intervalIntegrable _ _
    intro s hs
    rw [Function.comp_apply, ce (hsub hs)]
    apply mul_le_mul_of_nonneg_right _ (nD s (hsub hs))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_right hs.2 _) (neg_nonpos.mpr ha))
  have wwF : (∫ s in l..t, w s * (F ∘ clamp) s) ≤ ∫ s in l..t, F s := by
    apply integral_mono_on ht.1 ((cw.mul cf').intervalIntegrable _ _)
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le ht.1]
      exact cF.mono hsub
    intro s hs
    change w s * F (clamp s) ≤ F s
    rw [ce (hsub hs)]
    have hws : w s ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hs.1))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hws (nF s (hsub hs))
  rw [intervalIntegral.integral_const_mul] at wwD
  have Hr : w t * (E t + γ * (∫ s in l..t, D s)) ≤ E l + K * ∫ s in l..t, F s := by
    rw [mul_add, mul_left_comm (w t) γ]
    exact ((add_le_add le_rfl (mul_le_mul_of_nonneg_left wwD hγ)).trans H).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left wwF hK))
  have inv : Real.exp (a * (t - l)) * w t = 1 := by
    dsimp only [w]
    rw [← Real.exp_add, show a * (t - l) + -a * (t - l) = 0 by ring, Real.exp_zero]
  have result := mul_le_mul_of_nonneg_left Hr (Real.exp_nonneg (a * (t - l)))
  rwa [← mul_assoc, inv, one_mul] at result

end DufetelleMath.Analysis
