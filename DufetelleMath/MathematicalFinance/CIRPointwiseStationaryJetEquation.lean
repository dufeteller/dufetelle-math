/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialGraphLimits
import DufetelleMath.MathematicalFinance.CIRStationaryInitialHeavyRankLimit
import DufetelleMath.MathematicalFinance.CIRStationaryCovarianceMultiplier

/-! Stationary two-weight equations for a bounded pointwise limit of price paths. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

section ConstantApproximation

variable {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- On a constant approximating sequence, all four limiting entries are unchanged. -/
theorem PairedGraphLimit.eq_of_const {P Q : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁}
    (h : PairedGraphLimit (fun _ => P) Q) : Q = P := by
  have l : Q.light = P.light := ContinuousLinearMap.ext fun x =>
    tendsto_nhds_unique (h.light.1 x) tendsto_const_nhds
  have w : Q.heavy = P.heavy := ContinuousLinearMap.ext fun x =>
    tendsto_nhds_unique (h.heavy.1 x) tendsto_const_nhds
  have f : Q.raw = P.raw := funext fun x => tendsto_nhds_unique (h.raw x) tendsto_const_nhds
  have r : Q.ranked = P.ranked := funext fun g => funext fun x =>
    tendsto_nhds_unique (h.ranked g (fun _ => x) x tendsto_const_nhds) tendsto_const_nhds
  cases P
  cases Q
  congr 1

end ConstantApproximation

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T)

local notation "Corr" => C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)
local notation "PointCorr" => (Icc (0 : ℝ) T → ℝ → ℝ)
local notation "P[" r "]" => cirStationaryInitialJetEquation ha hb hν hr ξ j hT r
local notation "M[" w "," r "]" => cirStationaryCovarianceMultiplier hν hr j w hT a ξ r
local notation "R[" r "]" => cirStationaryInitialHeavyRankedLimit ha hb hν hr j hT M[true,r]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- A time-space correlation field determines both physical equations independently
of the approximating sequence. -/
noncomputable def cirPointwiseStationaryJetEquation (ρ₀ : PointCorr) :
    CIRPhysicalJetEquation ν rate j T :=
  cirStationaryJetEquationWithMultipliers ha hb hν hr ξ j hT M[false,ρ₀] M[true,ρ₀] R[ρ₀]

/-- Pointwise convergence with a common bound suffices at both weights and for the
heavy source evaluated at a converging sequence of light states. -/
theorem cirPointwiseStationaryJetEquation_limit {r : ℝ} {ρ₀ : PointCorr} (ρ : ℕ → Corr)
    (hB : ∀ i t x, |ρ i t x| ≤ r)
    (hρ : ∀ t x, Tendsto (fun i => ρ i t x) atTop (𝓝 (ρ₀ t x))) :
    PairedGraphLimit (fun i => P[ρ i])
      (cirPointwiseStationaryJetEquation ha hb hν hr ξ j hT ρ₀) := by
  have h₀ := hasStrongTransposeLimit_cirStationaryCovarianceMultiplier hν hr j false hT a ξ ρ hB hρ
  have h₁ := hasStrongTransposeLimit_cirStationaryCovarianceMultiplier hν hr j true hT a ξ ρ hB hρ
  exact cirStationaryJetEquationWithMultipliers_limit ha hb hν hr ξ j hT ρ M[false,ρ₀] M[true,ρ₀]
    R[ρ₀] h₀ h₁ (tendsto_cirStationaryInitialHeavyRanked ha hb hν hr ξ j hT ρ M[true,ρ₀] h₁)

/-- The extension to pointwise paths recovers the original two-weight equations
for every path continuous in the bounded-price norm. -/
theorem cirPointwiseStationaryJetEquation_eq_of_continuous (ρ : Corr) :
    cirPointwiseStationaryJetEquation ha hb hν hr ξ j hT (fun t x => ρ t x) = P[ρ] := by
  have hB (_i : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ) : |ρ t x| ≤ ‖ρ‖ :=
    (Real.norm_eq_abs _).symm.trans_le (((ρ t).norm_coe_le_norm x).trans (ρ.norm_coe_le_norm t))
  exact PairedGraphLimit.eq_of_const (cirPointwiseStationaryJetEquation_limit ha hb hν hr ξ j hT
    (ρ₀ := fun t x => ρ t x) (fun _ => ρ) hB (fun _ _ => tendsto_const_nhds))

end DufetelleMath.MathematicalFinance
