/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorProbeBound
import DufetelleMath.MathematicalFinance.CIRHistoryGenerator

/-! Scalar drift bounds on finite histories of the two-dimensional process. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} {Q A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "ev[" t "]" => (fun w : Ω => w t)

variable {hT : 0 ≤ T} {P : Measure (Icc (0:ℝ) T → ℝ × ℝ)} [IsProbabilityMeasure P]

private theorem factorProbe_integral_le (hp : ∀ t, ∀ᵐ w ∂P, 0 < (w t).2)
    (U : Set Ω) (t : Θ) (F : State → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ z, 0 ≤ z.2 → F z ≤ b) :
    (∫ z, F z ∂(P.restrict U).map ev[t]) ≤ b := by
  let R := (P.restrict U).map ev[t]
  have hR : R.real univ ≤ 1 := by
    unfold R
    rw [map_measureReal_apply (measurable_pi_apply t) MeasurableSet.univ, preimage_univ,
      measureReal_restrict_apply_univ]
    exact measureReal_le_one
  have ha : ∀ᵐ z ∂R, 0 < z.2 :=
    (ae_map_iff (measurable_pi_apply t).aemeasurable
      (measurableSet_lt measurable_const measurable_snd)).mpr (ae_restrict_of_ae (hp t))
  by_cases hi : Integrable F R
  · refine (integral_mono_ae hi (integrable_const b) (ha.mono fun z hz => hf z hz.le)).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hb hR
  rw [integral_undef hi]
  exact hb

theorem HasCIRHistoryGenerator.drift (hg : HasCIRHistoryGenerator ν rate ξ hT A C P)
    (hp : ∀ t, ∀ᵐ w ∂P, 0 < (w t).2)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) (v : State → ℝ) (hv : IsCIRGeneratorTest v)
    {b : ℝ} (hb : 0 ≤ b)
    (hG : ∀ u z, 0 ≤ z.2 → cirPhysicalSpatialGenerator ν rate ξ (A u) (C u) v z ≤ b) :
    let R := P.restrict {w | ∀ i ∈ I, w i ∈ B i}
    (∫ z, v z ∂R.map ev[t]) - (∫ z, v z ∂R.map ev[s]) ≤ b*(t.val-s.val) := by
  intro R
  have H := hg B hB I s t hs hst v hv
  rw [H.2]
  have ht : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  refine (integral_mono_ae H.1 (integrable_const b) (ae_of_all _ fun u =>
    factorProbe_integral_le hp _ _ _ hb (hG _))).trans ?_
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left ht, smul_eq_mul, mul_comm]

open scoped ContDiff in
/-- Uniform boundedness of the two price coefficients allows removal of
the price cutoff without any estimate on the pathwise price supremum. -/
theorem HasCIRHistoryGenerator.factorDrift (hg : HasCIRHistoryGenerator ν rate ξ hT A C P)
    (hp : ∀ t, ∀ᵐ w ∂P, 0 < (w t).2)
    {M N b : ℝ} (ha : ∀ t x, |A t x| ≤ M) (hc : ∀ t x, |C t x| ≤ N)
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ y, 0 ≤ y → (ν-rate*y)*deriv f y + y*deriv (deriv f) y ≤ b)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    let R := P.restrict {w | ∀ i ∈ I, w i ∈ B i}
    (∫ z, f z.2 ∂R.map ev[t]) - (∫ z, f z.2 ∂R.map ev[s]) ≤ ξ^2/2*b*(t.val-s.val) := by
  intro R
  obtain ⟨v,L,hL,hv,hbnd,hlim,hvG⟩ := exists_cirFactorProbes ν rate ξ ha hc hb hf cf hG
  obtain ⟨K,hK⟩ := cf.exists_bound_of_continuous hf.continuous
  have conv (i : Θ) : Tendsto (fun n => ∫ z, v n z ∂R.map ev[i]) atTop
      (𝓝 (∫ z, f z.2 ∂R.map ev[i])) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (hv n).1.continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs]
      exact (hbnd n z).trans (by simpa only [Real.norm_eq_abs] using hK z.2)
    exact ae_of_all _ fun z => tendsto_const_nhds.congr' ((hlim z).mono fun n hn => hn.symm)
  have he : Tendsto (fun n : ℕ => ξ^2/2*b + L/((n:ℝ)+1)) atTop (𝓝 (ξ^2/2*b)) := by
    simpa only [mul_one_div, mul_zero, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul L).const_add (ξ^2/2*b)
  refine le_of_tendsto_of_tendsto' ((conv t).sub (conv s)) (he.mul_const (t.val-s.val)) fun n => ?_
  exact hg.drift hp B hB I s t hs hst (v n) (hv n) (by positivity) (hvG n)

end DufetelleMath.MathematicalFinance
