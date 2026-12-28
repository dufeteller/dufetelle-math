/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalOrbitEnvelope
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Specialization of the physical envelope to the five coefficients of the complete light equation. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {a b ν rate : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)

/-- The complete light equation inherits a coefficient budget uniform in all centers and horizons. -/
theorem exists_cirCompensatedGaussianLightCoefficientEnvelope (hξ : 0 < ξ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} (hT : 0 ≤ T) (j : ℝ),
      let τ := volume.restrict (Ioc 0 T)
      let W := (Lp (Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)) ⊤ τ : Type)
      let lift (p : C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)) :=
        cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
      let A := lift (ContinuousMap.const _ (BoundedContinuousFunction.const ℝ a))
      let D := lift (cirGaussianCompensatedDriftPath ha.le hb)
      let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
      let C₀ := lift (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
      let L := lift (cirGaussianCompensatedOperatorPriceScorePath ha.le hb j)
      let Q := lift (cirGaussianCompensatedReactionPath ha.le hb)
      ∀ w ∈ ({A,D,C₀,L,Q} : Set W),
        let P := fun d : ℝ => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j false τ d w
        ContDiff ℝ n P ∧ ∀ k ≤ n, ‖iteratedDeriv k P 0‖ ≤ M := by
  obtain ⟨M,hM,hEnvelope⟩ := exists_cirCompensatedGaussianPhysicalOrbitEnvelope ha hb hν hr hξ n
  refine ⟨M,hM,?_⟩
  intro T hT j τ W lift A D ρ C₀ L Q w hw P
  have h := hEnvelope hT j false w
  simp only [cirBochnerPriceCoefficientWeight_light, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  exact h (hw.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inr))))

end DufetelleMath.MathematicalFinance
