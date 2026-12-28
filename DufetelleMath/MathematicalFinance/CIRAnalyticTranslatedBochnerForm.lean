/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRAnalyticSpatialForm

/-! Physical translated CIR forms in the bounded time space. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAnalyticTranslatedTimeFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAnalyticTranslatedTimeFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d

/-- At every fixed price shift, analytic bounded coefficient paths yield
analytic physical forms. The localization score contributes only a fixed field. -/
theorem analyticAt_cirBochnerTranslatedSpatialForm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (complete : Bool) (shift : ℝ) {a b c L σ q : D → W} {d : D}
    (ha : AnalyticAt ℝ a d) (hb : AnalyticAt ℝ b d) (hc : AnalyticAt ℝ c d)
    (hL : AnalyticAt ℝ L d) (hσ : AnalyticAt ℝ σ d) (hq : AnalyticAt ℝ q d) :
    AnalyticAt ℝ (fun p => cirBochnerTranslatedSpatialForm hν hr ξ j heavy complete
      (a p) (b p) (c p) (L p) (σ p) (q p) shift) d := by
  let S₀ : W →L[ℝ] W := P shift
  have ht (f : D → W) (hf : AnalyticAt ℝ f d) : AnalyticAt ℝ (fun p => S₀ (f p)) d :=
    (S₀.analyticAt (f d)).comp hf
  have hs (vertical : Bool) (f : D → W) (hf : AnalyticAt ℝ f d) :
      AnalyticAt ℝ (fun p => cirBochnerTranslatedScore hν hr j heavy shift vertical (f p)) d :=
    (ht f hf).add analyticAt_const
  exact analyticAt_cirBochnerSpatialFormClass hν hr ξ j heavy
    (cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete)
    (analyticAt_bochnerPair (ht a ha) (analyticAt_bochnerPair (ht b hb) (ht c hc)))
    (hs false L hL) (hs true σ hσ) (ht q hq)

end

end DufetelleMath.MathematicalFinance
