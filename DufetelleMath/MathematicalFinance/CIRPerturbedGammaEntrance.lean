/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPositiveParameters
import DufetelleMath.MathematicalFinance.CIRStationaryInitialTraceLaw
import Foundations.Probability.GammaPowerMoments

/-! Initial data of the positive-factor profile with the original gamma
law, including the inverse powers up to the perturbed threshold. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open LSV.PositiveFactor.Scaffold DufetelleMath.Probability

variable {b ν rate ξ r δ M : ℝ}

/-- The product entrance is unchanged by the perturbation. Only the
moment range in the positive-factor contract uses the reduced threshold. -/
theorem IsCIRPerturbedCoefficientBall.gammaEntrance
    (h : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hb : 1 < b) (hν : 0 < ν) (hk : 0 < rate) :
    PositiveInitialData (h.positiveParameters hr hM)
      ⟨cirStationaryInitialTraceLaw b ν rate,
        (cirStationaryInitialTraceLaw_probability_and_integrableSpot hb hν hk).1⟩ := by
  let _ : IsProbabilityMeasure (cirStationaryInitialPriceLaw b) :=
    isProbabilityMeasure_cirStationaryInitialPriceLaw hb.le
  let _ : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hk
  have hm : (h.positiveParameters hr hM).nu ≤ ν := by
    refine (h.profileThreshold hr hM).2.trans_eq ?_
    have hξ := h.xi_pos
    field_simp
  have hnull : NullSingletonClass (gammaMeasure ν rate) := by unfold gammaMeasure; infer_instance
  have hg : ∀ᵐ y ∂gammaMeasure ν rate, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, (gammaMeasure ν rate).ae_ne (0 : ℝ)] with y hy hn
    exact lt_of_le_of_ne hy hn.symm
  refine ⟨?_,?_,?_,(cirStationaryInitialTraceLaw_probability_and_integrableSpot hb hν hk).2⟩
  · exact Measure.quasiMeasurePreserving_snd.ae hg
  · intro m h
    exact (integrable_gammaMeasure_rpow hν hk (add_pos hν h)).comp_snd
      (μ := cirStationaryInitialPriceLaw b)
  · intro p _ hp
    have h₀ : 0 < ν + -p := by rw [← sub_eq_add_neg]; exact sub_pos.mpr (hp.trans_le hm)
    exact (integrable_gammaMeasure_rpow hν hk h₀).comp_snd (μ := cirStationaryInitialPriceLaw b)

end DufetelleMath.MathematicalFinance
