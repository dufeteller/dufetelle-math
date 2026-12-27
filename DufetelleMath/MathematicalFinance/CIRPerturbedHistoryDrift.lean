/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedFactorProbe
import DufetelleMath.MathematicalFinance.CIRHistoryFactorDrift
import DufetelleMath.MathematicalFinance.CIRPerturbedCoordinateLaw

/-! Conditional generator bounds for the perturbed factor on finite histories. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

open private factorProbe_integral_le from DufetelleMath.MathematicalFinance.CIRHistoryFactorDrift

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T ξ a : ℝ} {c : ℝ → ℝ → ℝ} {k : ℕ}
    {e : cirFactorDirections T × cirJointVarianceDirections T k × cirJointVarianceDirections T k}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Dr" => cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1)
local notation "Va" => cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1)
local notation "ev[" t "]" => (fun w : Ω => w t)

variable {hT : 0 ≤ T} {P : Measure (Icc (0:ℝ) T → ℝ × ℝ)} [IsProbabilityMeasure P]

theorem HasCIRPerturbedHistoryGenerator.drift (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e P)
    (hp : ∀ t, ∀ᵐ w ∂P, 0 < (w t).2)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) (v : State → ℝ) (hv : IsCIRGeneratorTest v)
    {b : ℝ} (hb : 0 ≤ b)
    (hG : ∀ u z, 0 ≤ z.2 → cirPerturbedSpatialGenerator ν rate a ξ c w p e u v z ≤ b) :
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
/-- Linear growth of the coefficient envelope allows removal of
the price cutoff without any estimate on the pathwise price supremum. -/
theorem HasCIRPerturbedHistoryGenerator.factorDrift (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e P)
    (hp : ∀ t, ∀ᵐ w ∂P, 0 < (w t).2)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    {b : ℝ}
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ (t : Θ) (y : ℝ), 0 ≤ y →
      Dr t y * deriv f y + Va t y / 2 * deriv (deriv f) y ≤ b)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    let R := P.restrict {w | ∀ i ∈ I, w i ∈ B i}
    (∫ z, f z.2 ∂R.map ev[t]) - (∫ z, f z.2 ∂R.map ev[s]) ≤ b*(t.val-s.val) := by
  intro R
  obtain ⟨v,L,hL,hv,hbnd,hlim,hvG⟩ := exists_cirPerturbedFactorProbes ν rate a ξ e hc hw hp₀ hb hf cf hG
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
  have he : Tendsto (fun n : ℕ => b + L/((n:ℝ)+1)) atTop (𝓝 (b)) := by
    simpa only [mul_one_div, mul_zero, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul L).const_add (b)
  refine le_of_tendsto_of_tendsto' ((conv t).sub (conv s)) (he.mul_const (t.val-s.val)) fun n => ?_
  exact hg.drift hp B hB I s t hs hst (v n) (hv n) (by positivity) (hvG n)

end DufetelleMath.MathematicalFinance
