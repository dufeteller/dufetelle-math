/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMomentBandOperator

/-! Square-integrable time paths of the uniformly bounded scalar moment band. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirBochnerMomentBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerMomentBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "I" => Icc j (j+1)
local notation "M" => cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
local notation "K" => Real.exp (Real.sqrt 2/2)*(Real.sqrt (1+1/ν)+1)

/-- The normalized gamma moment on a unit band is square-integrable in
time with values in continuous price functions, with a uniform norm bound. -/
theorem exists_cirBochnerNormalizedMomentBandOperator :
    ∃ R : Lp V 2 τ →L[ℝ] Lp C(I,ℝ) 2 τ, ‖R‖ ≤ K ∧
      ∀ u, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, R u t ⟨x,hx⟩ = M (u t) x := by
  obtain ⟨R,hR,he⟩ := exists_cirNormalizedMomentBandOperator hν hr j heavy
  let S := R.compLpL 2 τ
  refine ⟨S,R.norm_compLpL_le.trans hR,?_⟩
  intro u
  filter_upwards [R.coeFn_compLpL u] with t ht
  have hS : S u t = R (u t) := ht
  exact (he (u t)).mono (fun x hx hm => (congrArg (fun r : C(I,ℝ) => r ⟨x,hm⟩) hS).trans (hx hm))

end DufetelleMath.MathematicalFinance
