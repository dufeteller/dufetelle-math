/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicRenormalizedHigherEnergyGraph
import Foundations.Analysis.AnalyticTerminalPayoff

/-! Terminal price remainders for the analytic periodic branch. -/

open Set

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s

/-- The terminal trace acting on the renormalized periodic state graph. -/
noncomputable def periodicRenormalizedTerminalTrace {T : ℝ} (hT : 0 ≤ T) (s : ℕ) [Fact (4 ≤ s)] :
    X hT s →L[ℝ] H (s+1) :=
  (periodicHigherTerminalTrace hT s).comp (periodicRenormalizedToOriginal hT s)

set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The price of a linear terminal payoff on the periodic branch inherits
its first and second Taylor remainder bounds. -/
theorem periodicTerminalPayoff_taylor_segment_remainders
    {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {u : D → X hT s} {S : Set D} (hS : IsOpen S) (hu : AnalyticOnNhd ℝ u S)
    (x v : D) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S)
    {U₂ U₃ : ℝ} (h₂ : ∀ e ∈ S, ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂)
    (h₃ : ∀ e ∈ S, ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃)
    (Φ : H (s+1) →L[ℝ] ℝ) :
    let tr := periodicRenormalizedTerminalTrace hT s
    let price (z : D) := Φ (tr (u z))
    ‖price (x+v) - price x - fderiv ℝ price x v‖ ≤ ‖Φ‖ * ‖tr‖ * (U₂ * ‖v‖^2 / 2) ∧
      ‖price (x+v) - price x - fderiv ℝ price x v -
          (1/2 : ℝ) • iteratedFDeriv ℝ 2 price x (fun _ => v)‖ ≤ ‖Φ‖ * ‖tr‖ * (U₃ * ‖v‖^3 / 6) := by
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  exact Analysis.terminalPayoff_taylor_segment_remainders hS hu x v hseg h₂ h₃
    (periodicRenormalizedTerminalTrace hT s) Φ

end DufetelleMath.MathematicalFinance
