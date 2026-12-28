/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedRankSource
import DufetelleMath.MathematicalFinance.CIRFullLinearizedBochnerForm
import DufetelleMath.MathematicalFinance.CIRHeavyRankFluxOrbit
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad

/-! Project the complete light state before constructing the heavy CIR rank load. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirProjectedRankBochnerGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirProjectedRankBochnerGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" b "]" => (Lp B[b] ⊤ τ : Type)
local notation "U" => (Lp V[false] 2 τ : Type)
local notation "C" => ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false

/-- The light rank correction is the bounded class that must be added to
its full linearized form to recover its physical local form. -/
noncomputable def cirFullLightProjectedBochnerRank (ξ : ℝ) (a b c L q : W[false]) :
    Lp (V[false] →L[ℝ] Y[false]) ⊤ τ :=
  cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0-
    cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q

/-- Almost everywhere the bounded light rank class is the physical rank
source applied to the centered state. -/
theorem cirFullLightProjectedBochnerRank_ae (ξ : ℝ) (a b c L q : W[false]) :
    cirFullLightProjectedBochnerRank hν hr j ξ a b c L q =ᵐ[τ] fun t =>
      cirFullLightProjectedRankSource hν hr j (a t) (b t) (c t) (L t) := by
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0
  let B := cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q
  filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ j false false a b c L 0 q 0,
    cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a b c L q,Lp.coeFn_sub A B,
    Lp.coeFn_zero B[false] ⊤ τ] with t ht hu hs hz
  have hA : A t = cirLocalSpatialForm hν hr ξ j false (a t) (b t) (c t) (L t) 0 (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false,
      show (0 : W[false]) t = 0 from hz] using ht
  change (A-B : Lp (V[false] →L[ℝ] Y[false]) ⊤ τ) t = _
  rw [hs,Pi.sub_apply,hA,show B t = _ from hu,← cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr j ξ]
  abel

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- The heavy load is formed using the gamma-centered component of the
full light Bochner state, with no vertical rank current. -/
noncomputable def cirFullHeavyProjectedBochnerLoad (a b c L σ : W[true]) (u : U) : Lp Y[true] 2 τ :=
  cirBochnerTranslatedFluxLoad hν hr j true L σ
    (cirBochnerHeavyRankFluxPair hν hr j a b c ((C).compLpL 2 τ u)) 0

/-- This bounded heavy Bochner load agrees with the projected physical
rank operator on almost every time fibre. -/
theorem cirFullHeavyProjectedBochnerLoad_ae (a b c L σ : W[true]) (u : U) :
    cirFullHeavyProjectedBochnerLoad hν hr j a b c L σ u =ᵐ[τ] fun t =>
      cirFullHeavyProjectedRankSource hν hr j (a t) (b t) (c t) (L t) (u t) := by
  let cu := (C).compLpL 2 τ u
  let F := cirBochnerHeavyRankFluxPair hν hr j a b c cu
  let Q := cirBochnerTranslatedFluxLoad hν hr j true L σ F 0
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j true L σ F 0,
    cirBochnerHeavyRankFluxPair_ae hν hr j a b c cu,(C).coeFn_compLpL u] with t ht hF hcu
  have he : Q t = cirPhysicalFluxPairSource hν hr j true (L t) (σ t) (F t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using ht
  change Q t = _
  ext v : 1
  rw [he,show F t = _ from hF,show cu t = _ from hcu]
  let X := cirEnergyFluxTestCoordinate hν hr j true false (Lp.aestronglyMeasurable (L t)) (ae_norm_le_Lp_top (L t))
  let Y := cirEnergyFluxTestCoordinate hν hr j true true (Lp.aestronglyMeasurable (σ t)) (ae_norm_le_Lp_top (σ t))
  let H := Lp ℝ 2 μ[true]
  let r := cirLightToHeavyPhysicalRankFlux hν hr j (a t) (b t) (c t) (C (u t))
  change ⟪r,X v⟫_ℝ + ⟪(0 : H),Y v⟫_ℝ = ⟪r,X v⟫_ℝ
  rw [inner_zero_left,add_zero]

end DufetelleMath.MathematicalFinance
