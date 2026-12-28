/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaDerivativeAt
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentOperator
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTimeWeakTests
import DufetelleMath.MathematicalFinance.CIRMovingKernelTangent

/-! The derivative of the original-gamma observation along a moving tilt. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirMovingMarginalDerivativeGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingMarginalDerivativeSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)
local notation "L" => cirVariableGammaMoment hν hr j heavy 0
local notation "P[" a "," h "]" => (cirClosedEnergyMarginal hν hr j heavy).comp
  (cirEnergyGraph_inverseTilt hν hr j heavy a h)

private theorem cirMovingMarginal_apply_gammaClass (a : ℝ) (ha : 0 ≤ a) :
    P[a,ha] = L (cirInverseTiltGammaClass ν₀ hr a ha) := by
  ext u : 1
  let f (y : ℝ) := Real.exp (-a*y/2)
  let hf : MemLp f 2 γ := memLp_cirInverseTilt_gamma ν₀ hr a ha
  have he : P[a,ha] u = cirClosedEnergyFactorMoment hν hr j heavy hf 0 u :=
    cirClosedEnergyMarginal_inverseTilt_eq_factorMoment hν hr j heavy a ha u
  have hMoment : L (cirInverseTiltGammaClass ν₀ hr a ha) u =
      cirClosedEnergyFactorMoment hν hr j heavy (Lp.memLp (hf.toLp f)) 0 u :=
    congrArg (fun M : V →L[ℝ] H => M u)
      (cirVariableGammaMoment_apply hν hr j heavy 0 (cirInverseTiltGammaClass ν₀ hr a ha))
  exact he.trans ((cirClosedEnergyFactorMoment_congr_profile hν hr j heavy
    (Lp.memLp (hf.toLp f)) hf hf.coeFn_toLp 0 u).symm.trans hMoment.symm)

/-- Differentiation of the original-gamma observation at any nonnegative tilt
uses the tilted first-factor profile as a bounded operator on the fixed graph. -/
theorem hasDerivWithinAt_cirMovingMarginal (a : ℝ) (ha : 0 ≤ a) :
    let Q (b : ℝ) := if hb : 0 ≤ b then P[b,hb] else P[0,le_rfl]
    HasDerivWithinAt Q (L (cirInverseTiltGammaSlope ν₀ hr a ha)) (Ici 0) a := by
  intro Q
  let f (b : ℝ) := if hb : 0 ≤ b then cirInverseTiltGammaClass ν₀ hr b hb else cirInverseTiltGammaClass ν₀ hr 0 le_rfl
  have he : ∀ b : ℝ, Q b = L (f b) := by
    intro b
    by_cases hb : 0 ≤ b
    · exact (dite_eq_left hb).trans ((cirMovingMarginal_apply_gammaClass hν hr j heavy b hb).trans
        (congrArg (L) (dite_eq_left hb : f b = _)).symm)
    · exact (dite_eq_right hb).trans ((cirMovingMarginal_apply_gammaClass hν hr j heavy 0 le_rfl).trans
        (congrArg (L) (dite_eq_right hb : f b = _)).symm)
  have h := (L).hasFDerivAt.comp_hasDerivWithinAt a (hasDerivWithinAt_cirInverseTiltGammaClass ν₀ hr a ha)
  rw [show Q = fun b => L (f b) from funext he]
  exact h

/-- Along any differentiable nonnegative tilt path the time derivative of the
center constraint is the time-scaled first tilted moment of the state. -/
theorem cirMovingMarginal_tangent_at {I : Set ℝ} {t a' : ℝ} {a : ℝ → ℝ} {u : ℝ → V} {v : V}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (ha : ∀ r ∈ I, 0 ≤ a r) (haD : HasDerivWithinAt a a' I t) (hu : HasDerivWithinAt u v I t)
    (hZero : ∀ r (hrI : r ∈ I), cirMovingCenteredObservation hν hr j heavy (a r) (ha r hrI) (u r) = 0) :
    P[a t,ha t ht] v = -a' • (L (cirInverseTiltGammaSlope ν₀ hr (a t) (ha t ht)) (u t)) := by
  let Q (b : ℝ) := if hb : 0 ≤ b then P[b,hb] else P[0,le_rfl]
  let R := L (cirInverseTiltGammaSlope ν₀ hr (a t) (ha t ht))
  have hQ : HasDerivWithinAt Q R (Ici 0) (a t) := hasDerivWithinAt_cirMovingMarginal hν hr j heavy (a t) (ha t ht)
  have hD := (hQ.scomp t haD ha).clm_apply hu
  have hConst : HasDerivWithinAt (fun r => Q (a r) (u r)) (0 : H) I t :=
    (hasDerivWithinAt_const t I (0 : H)).congr_of_mem (fun r hrI =>
      (congrArg (fun M : V →L[ℝ] H => M (u r)) (dite_eq_left (ha r hrI) : Q (a r) = _)).trans
        ((cirConstantMarginalProjection_apply_eq_zero_iff hν hr j heavy _).mp (hZero r hrI))) ht
  have htEval : Q (a t) = P[a t,ha t ht] := dite_eq_left (ha t ht)
  have he : (0 : H) = (a' • R) (u t)+Q (a t) v :=
    (hConst.derivWithin hI).symm.trans (hD.derivWithin hI)
  rw [htEval,ContinuousLinearMap.smul_apply] at he
  calc
    P[a t,ha t ht] v = -(a' • R (u t)) := eq_neg_of_add_eq_zero_right he.symm
    _ = _ := (neg_smul a' (R (u t))).symm

end DufetelleMath.MathematicalFinance
