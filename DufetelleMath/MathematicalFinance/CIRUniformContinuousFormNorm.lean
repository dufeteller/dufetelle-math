/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformSpatialFormNorm
import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity
import Mathlib.Topology.ContinuousMap.Compact

/-! Uniform bounds for continuous physical CIR coefficient families. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirContinuousFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirContinuousFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirContinuousFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "C" => cirHardyMultiplierBudget ν rate false

/-- The continuous physical form with the local or full horizontal current. -/
noncomputable def cirContinuousSelectedSpatialForm (complete : Bool) (a D c L σ q : C(Θ,B)) :
    C(Θ,V →L[ℝ] V →L[ℝ] ℝ) :=
  if complete then
    ⟨fun t => cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t),
      continuous_cirLinearizedSpatialForm hν hr j heavy ξ a D c L σ q
        a.continuous D.continuous c.continuous L.continuous σ.continuous q.continuous⟩
  else
    ⟨fun t => cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t),
      continuous_cirLocalSpatialForm hν hr j heavy ξ a D c L σ q
        a.continuous D.continuous c.continuous L.continuous σ.continuous q.continuous⟩

/-- Common uniform bounds on the coefficients and current map control the
continuous-family form norm, independently of time horizon and price center. -/
theorem norm_cirContinuousSelectedSpatialForm_uniform_le (complete : Bool) (a D c L σ q : C(Θ,B))
    {M K : ℝ} (hM : 0 ≤ M) (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete‖ ≤ K)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M)
    (hσ : ∀ t, ‖σ t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M) :
    ‖cirContinuousSelectedSpatialForm hν hr ξ j heavy complete a D c L σ q‖ ≤
      K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M := by
  have hK₀ : 0 ≤ K := (norm_nonneg (cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete)).trans hK
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have h := norm_cirSelectedSpatialForm_uniform_le hν hr ξ j heavy complete (a t,D t,c t) (L t) (σ t) (q t)
    hK (hb t) (hL t) (hσ t) (hq t)
  cases complete <;> exact h

end DufetelleMath.MathematicalFinance
