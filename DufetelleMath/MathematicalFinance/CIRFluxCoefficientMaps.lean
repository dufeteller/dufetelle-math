/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity

/-! Bounded linear dependence of the CIR fluxes on their coefficients. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirFluxCoefficientGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFluxCoefficientGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)

private noncomputable def cirFluxCoefficientAction (P : V →L[ℝ] H) : B →L[ℝ] V →L[ℝ] H :=
  ((ContinuousLinearMap.compL ℝ V H H).flip P).comp (lpTopMultiplier μ 2)

private noncomputable def cirFluxCoefficientA (m : Measure (ℝ × ℝ)) :
    (Lp ℝ ⊤ m × Lp ℝ ⊤ m × Lp ℝ ⊤ m) →L[ℝ] Lp ℝ ⊤ m :=
  ContinuousLinearMap.fst ℝ _ _

private noncomputable def cirFluxCoefficientD (m : Measure (ℝ × ℝ)) :
    (Lp ℝ ⊤ m × Lp ℝ ⊤ m × Lp ℝ ⊤ m) →L[ℝ] Lp ℝ ⊤ m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

private noncomputable def cirFluxCoefficientC (m : Measure (ℝ × ℝ)) :
    (Lp ℝ ⊤ m × Lp ℝ ⊤ m × Lp ℝ ⊤ m) →L[ℝ] Lp ℝ ⊤ m :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The normalized local horizontal flux is a bounded linear function of
its three (L^∞) coefficient classes. -/
noncomputable def cirLocalHorizontalFluxCoefficientMap : (B × B × B) →L[ℝ] V →L[ℝ] H :=
  let A := cirFluxCoefficientA μ
  let D := cirFluxCoefficientD μ
  let c := cirFluxCoefficientC μ
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let I := cirClosedEnergyGraph_hardyMul hν hr j heavy true
  let S := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let F := cirFluxCoefficientAction (j := j) (heavy := heavy)
  let d := (Real.sqrt (rate/ν))⁻¹
  (F X).comp ((1/2 : ℝ) • A)+d • (F Y).comp c+
    d • ((F I).comp (ν • c)+(F S).comp ((rate/ν) • D-rate • c))

theorem cirLocalHorizontalFluxCoefficientMap_apply (a D c : B) :
    cirLocalHorizontalFluxCoefficientMap hν hr j heavy (a,D,c) =
      cirLocalHorizontalFlux hν hr j heavy a D c := rfl

/-- The normalized rank-one current is also bounded linear in the same
three coefficient classes. -/
noncomputable def cirRankOneFluxCoefficientMap : (B × B × B) →L[ℝ] V →L[ℝ] H :=
  let A := cirFluxCoefficientA μ
  let D := cirFluxCoefficientD μ
  let c := cirFluxCoefficientC μ
  let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
  let W := cirRankOneFactorLift hν hr j heavy false
  let R := cirRankOneFactorLift hν hr j heavy true
  let F := cirFluxCoefficientAction (j := j) (heavy := heavy)
  (F (W.comp kx)).comp ((1/2 : ℝ) • A)+(F (R.comp k)).comp ((ν/2) • c)+
    (F (W.comp k)).comp (D-(ν/2) • c)

theorem cirRankOneFluxCoefficientMap_apply (a D c : B) :
    cirRankOneFluxCoefficientMap hν hr j heavy (a,D,c) =
      cirLinearizedRankOneFlux hν hr j heavy a D c := rfl

/-- The full normalized current including the gamma moment correction
is a bounded linear function of the three physical coefficients. -/
noncomputable def cirLinearizedHorizontalFluxCoefficientMap : (B × B × B) →L[ℝ] V →L[ℝ] H :=
  cirLocalHorizontalFluxCoefficientMap hν hr j heavy-cirRankOneFluxCoefficientMap hν hr j heavy

theorem cirLinearizedHorizontalFluxCoefficientMap_apply (a D c : B) :
    cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy (a,D,c) =
      cirLinearizedHorizontalFlux hν hr j heavy a D c := rfl

/-- The score correction to either test coordinate is bounded and linear
in its normalized coefficient field. -/
noncomputable def cirFluxTestScoreCoefficientMap (vertical : Bool) : B →L[ℝ] V →L[ℝ] H :=
  (if vertical then 1 else Real.sqrt (rate/ν)) •
    cirFluxCoefficientAction (j := j) (heavy := heavy) (cirClosedEnergyGraph_hardyMul hν hr j heavy false)

theorem cirFluxTestScoreCoefficientMap_apply (vertical : Bool) (b : B) :
    cirEnergyFluxTestCoordinate hν hr j heavy vertical (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) =
      cirClosedEnergyGraph_component ν rate μ (if vertical then 2 else 1)+
        cirFluxTestScoreCoefficientMap hν hr j heavy vertical b := rfl

end

end DufetelleMath.MathematicalFinance
