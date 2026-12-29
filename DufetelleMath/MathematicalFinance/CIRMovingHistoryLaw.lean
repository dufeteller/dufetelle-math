/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingObservableField
import DufetelleMath.MathematicalFinance.CIRMovingCoordinateFourth

/-! Continuous Brownian realization of a calibrated coordinate history law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory DufetelleMath.MeasureTheory
variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))

/-- For prescribed coordinate marginals, the history generator supplies a
continuous realization with exactly the same full coordinate law. -/
theorem HasCIRHistoryGenerator.movingContinuousLaw (hT : 0 < T)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Θ → Measure State} (hm : HasCIRSpaceTimeLaw m)
    (hp : ∀ t, P.map (fun w => w t) = m t)
    (hg : HasCIRHistoryGenerator ν rate ξ hT.le A C P)
    (hb : IsCIRBoundedField A C) (hc : ∀ t, Continuous (A t) ∧ Continuous (C t)) :
    ∃ R : Measure Traj, IsProbabilityMeasure R ∧ R.map ev = P := by
  obtain ⟨D,hD,hy⟩ := hm.coordinateFourth hp
  obtain ⟨M,hM⟩ := hb.2.2.1
  obtain ⟨N,hN⟩ := hb.2.2.2
  have ha (t : ℝ) (_ : t ∈ Icc 0 T) : Continuous (A t) ∧ Continuous (C t) ∧
      (∀ x, |A t x| ≤ max M N) ∧ (∀ x, |C t x| ≤ max M N) :=
    ⟨(hc t).1,(hc t).2,fun x => (hM t x).trans (le_max_left _ _),
      fun x => (hN t x).trans (le_max_right _ _)⟩
  obtain ⟨X,hX,hx⟩ := hg.continuous_projection hT hD hy ha (ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨Y,hY,hn⟩ := hg.continuous_projection hT hD hy ha (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine exists_continuous_lift_of_modification (fun t w => (X t w,Y t w))
    (fun w => (hX w).prodMk (hY w)) fun t => ⟨(hx t).1.prodMk (hn t).1,?_⟩
  exact ((hx t).2.and (hn t).2).mono fun _ hv => Prod.ext hv.1 hv.2

/-- A coordinate history equation with the prescribed absolutely continuous
marginals gives the canonical interior Brownian law for the frozen coefficients.
The resulting path law has those marginals at every date. -/
theorem IsCIRFrozenField.of_movingHistory (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hT : 0 < T)
    {a ρ : ℝ × ℝ → ℝ} (h : IsCIRFrozenField ν rate ξ A C a ρ)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Θ → Measure State} (hm : HasCIRSpaceTimeLaw m)
    (hp : ∀ t, P.map (fun w => w t) = m t) {q : ℝ → ℝ}
    (hac : ∀ t, m t ≪ cirPriceGammaLaw ν rate q)
    (hg : HasCIRHistoryGenerator ν rate ξ hT.le A C P) :
    ∃ R : Measure Traj, R.map ev = P ∧ (∀ t, R.map (fun w => w t) = m t) ∧
      IsCIRInteriorLaw hT.le ξ ν rate A C R ∧
      IsCIRFrozenLaw hT ν rate ξ A C a ρ (m ⟨0,le_rfl,hT.le⟩) R := by
  obtain ⟨hf,hc⟩ := h.observable hν hr
  obtain ⟨R,hR,he⟩ := hg.movingContinuousLaw hT hm hp hf hc
  have hmap (t : Θ) : (R.map ev).map (fun w => w t) = m t := he.symm ▸ hp t
  have heval (t : Θ) : R.map (fun w => w t) = m t := by
    have H := hmap t
    have hm' : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval i
    rw [Measure.map_map (measurable_pi_apply t) hm'] at H
    exact H
  have hpos (t : Θ) := cirFactorPositive_of_ac R ν rate q t ((hmap t).symm ▸ hac t)
  have hg' : HasCIRHistoryGenerator ν rate ξ hT.le A C (R.map ev) := he.symm ▸ hg
  obtain ⟨M,hM⟩ := hf.2.2.1
  obtain ⟨N,hN⟩ := hf.2.2.2
  have hi : IsCIRInteriorLaw hT.le ξ ν rate A C R :=
    ⟨hR,cirHistoryFactorPositive hT.le R hν hr hg' hpos hM hN,hf,
      fun _ hφ => HasCIRHistoryGenerator.martingale hT.le R hg' hf hφ⟩
  exact ⟨R,he,heval,hi,h.law hν hr hξ hT hm hi heval⟩

end DufetelleMath.MathematicalFinance
