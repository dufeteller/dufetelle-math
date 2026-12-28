/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyTrace
import Foundations.Analysis.TerminalTraceTransposition

/-! Transposition of the terminal trace through the periodic tangent inverse. -/

open Set MeasureTheory

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev V (s : ℕ) := periodicSobolevHn 1 1 (s + 1)
private abbrev Y (T : ℝ) (s : ℕ) := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

/-- The continuous Sobolev trace of a higher parabolic graph trajectory. -/
def periodicHigherContinuousTrace {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    X T s →L[ℝ] C(↥(Icc 0 T), V s) :=
  (exists_periodicHigherEnergyGraph_bounded_trace (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one hT s).choose

/-- The trace agrees with the graph value after spatial restriction. -/
theorem periodicHigherContinuousTrace_spec {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) :
    let tr := periodicHigherContinuousTrace hT s u
    tr ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
      (fun t => tr (Analysis.clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)]
        fun t => periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1)) (u.val.1 t) :=
  (exists_periodicHigherEnergyGraph_bounded_trace (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one hT s).choose_spec u

/-- Evaluation of the parabolic graph at the final time is a bounded linear map. -/
def periodicHigherTerminalTrace {T : ℝ} (hT : 0 ≤ T) (s : ℕ) : X T s →L[ℝ] V s :=
  (ContinuousMap.evalCLM ℝ (⟨T, right_mem_Icc.mpr hT⟩ : ↥(Icc 0 T))).comp (periodicHigherContinuousTrace hT s)

/-- Linear map from terminal payoffs to dual source functionals. -/
def periodicHigherTerminalAdjoint {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (L : X T s →L[ℝ] Y T s) :
    (V s →L[ℝ] ℝ) →L[ℝ] (Y T s →L[ℝ] ℝ) :=
  @Analysis.terminalTraceTransposition (X T s) (Y T s) (V s)
    (inferInstanceAs (NormedAddCommGroup (X T s))) (inferInstanceAs (NormedSpace ℝ (X T s)))
    (inferInstanceAs (NormedAddCommGroup (Y T s))) (inferInstanceAs (NormedSpace ℝ (Y T s)))
    (inferInstanceAs (NormedAddCommGroup (V s))) (inferInstanceAs (NormedSpace ℝ (V s)))
    L (periodicHigherTerminalTrace hT s)

set_option maxHeartbeats 1500000 in
/-- The continuous Sobolev trace determines the terminal adjoint uniquely. -/
theorem periodicHigherTerminalAdjoint_spec {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (L : X T s →L[ℝ] Y T s) (hL : L.IsInvertible) (Φ : V s →L[ℝ] ℝ) :
    let adj := periodicHigherTerminalAdjoint hT s L Φ
    let tr := periodicHigherTerminalTrace hT s
    (∀ z, adj (L z) = Φ (tr z)) ∧
      (∀ other : Y T s →L[ℝ] ℝ, (∀ z, other (L z) = Φ (tr z)) → other = adj) := by
  have spec := @Analysis.terminalTraceTransposition_spec (X T s) (Y T s) (V s)
    (inferInstanceAs (NormedAddCommGroup (X T s))) (inferInstanceAs (NormedSpace ℝ (X T s)))
    (inferInstanceAs (NormedAddCommGroup (Y T s))) (inferInstanceAs (NormedSpace ℝ (Y T s)))
    (inferInstanceAs (NormedAddCommGroup (V s))) (inferInstanceAs (NormedSpace ℝ (V s)))
    L hL (periodicHigherTerminalTrace hT s) Φ
  exact ⟨spec.1, spec.2.1⟩

end
end DufetelleMath.MathematicalFinance
