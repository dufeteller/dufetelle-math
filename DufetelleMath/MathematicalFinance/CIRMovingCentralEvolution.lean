/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightedEvolution

/-! Transport the realization to the central chart given by an arbitrary zero centre. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "P[" b "]" => cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)
local notation "D[" α "," ha "]" => cirPivotInverseTilt hν (rate:=rate) j false α ha
open ProbabilityTheory DufetelleMath.MeasureTheory
local notation "Op" => (H →L[ℝ] H)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Θ → State))
variable {ξ b : ℝ} (hT : 0 < T) {A C : ℝ → ℝ → ℝ} {a ρ : ℝ × ℝ → ℝ}
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "Q[" α "]" => (fun t : Θ => cirMovingWeightedLaw ν rate b ((α) t))

include hr in
/-- The probability marginals are prescribed via the untilted trace of
one propagated vector. The resulting continuous law preserves the entire
transition law, in addition to the one-time calibration. -/
theorem cirMovingWeighted_centralRealization (hj : j = 0) (hξ : 0 < ξ) (hb : 1 ≤ b)
    (hf : IsCIRFrozenField ν rate ξ A C a ρ)
    (α : Θ → ℝ) (ha : ∀ t, 0 ≤ α t)
    {F : Θ → Θ → Op} (h : IsCIRMovingPricingEvolution hT.le ν rate ξ A C Q[α] F)
    {m : Θ → Measure State} (hm : HasCIRSpaceTimeLaw m)
    (u : H) (hu : ∀ᵐ z ∂μ₀, 0 ≤ u z)
    (he : ∀ t : Θ, m t = (P[b]).withDensity (fun z =>
      ENNReal.ofReal (D[(α t),(ha t)] (F start t u) z))) :
    ∃ (K : Θ → Θ → Kernel State State) (R : Measure Traj),
      IsL2KernelFlow Q[α] F K ∧ HasTransitionLaw m K (R.map ev) ∧
      (∀ t, R.map (fun w => w t) = m t) ∧ IsCIRInteriorLaw hT.le ξ ν rate A C R ∧
      IsCIRFrozenLaw hT ν rate ξ A C a ρ (m start) R := by
  subst j
  exact cirMovingWeighted_realization hν hr hT hξ hb hf α ha h hm u hu he

end DufetelleMath.MathematicalFinance
