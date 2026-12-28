/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBoundedFields
import DufetelleMath.MathematicalFinance.CIRBochnerAffineFluxSource
import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceDerivative
import DufetelleMath.MathematicalFinance.CIRShiftedFormDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translated normalized physical flux loads on the dual time space. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTranslatedLoadGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTranslatedLoadGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "Q" => fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d

/-- The normalized source with translated currents and corrected test scores. -/
noncomputable def cirBochnerTranslatedFluxLoad (L σ : W) (f : F) (d : ℝ) : Lp Y 2 τ :=
  let b := bochnerPair (cirBochnerTranslatedScore hν hr j heavy d false L)
    (cirBochnerTranslatedScore hν hr j heavy d true σ)
  lpTopOperatorFamily (X := H × H) («Y» := Y) τ 2 (cirFluxSourceOperatorClass hν hr j heavy b) (Q d f)

/-- The physical translated flux load inherits the price smoothness of
its two bounded scores and its normalized pair of source fields. -/
theorem contDiff_cirBochnerTranslatedFluxLoad (L σ : W) (f : F) (n : ℕ)
    (hL : ContDiff ℝ n (fun d => P d L)) (hσ : ContDiff ℝ n (fun d => P d σ))
    (hf : ContDiff ℝ n (fun d => Q d f)) :
    ContDiff ℝ n (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hL₁ := (contDiff_cirBochnerTranslatedScore hν hr j heavy n false L hL).contDiffAt (x := x)
  have hσ₁ := (contDiff_cirBochnerTranslatedScore hν hr j heavy n true σ hσ).contDiffAt (x := x)
  exact contDiffAt_cirBochnerFluxLoadOfClass hν hr j heavy (contDiffAt_bochnerPair hL₁ hσ₁) hf.contDiffAt

/-- The translated load agrees with the pointwise physical transpose. -/
theorem cirBochnerTranslatedFluxLoad_ae (L σ : W) (f : F) (d : ℝ) :
    cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d =ᵐ[τ] fun t =>
      cirPhysicalFluxPairSource hν hr j heavy
        (cirPriceShiftTestScore hν hr j d heavy false (L t))
        (cirPriceShiftTestScore hν hr j d heavy true (σ t)) (cirPriceShiftFluxPair hν hr j d heavy (f t)) := by
  let L' := cirBochnerTranslatedScore hν hr j heavy d false L
  let σ' := cirBochnerTranslatedScore hν hr j heavy d true σ
  let b := bochnerPair L' σ'
  let M := cirFluxSourceOperatorClass hν hr j heavy b
  let G := cirPriceShiftFluxPair hν hr j d heavy
  have he := lpTopOperatorFamily_ae M (Q d f)
  refine he.trans ?_
  filter_upwards [cirFluxSourceOperatorClass_ae hν hr j heavy b,bochnerPair_ae L' σ',
    cirBochnerTranslatedScore_ae hν hr j heavy d false L,
    cirBochnerTranslatedScore_ae hν hr j heavy d true σ,G.coeFn_compLpL f] with t hm hb hL hσ hu
  change M t = _ at hm
  change b t = _ at hb
  change L' t = _ at hL
  change σ' t = _ at hσ
  change Q d f t = _ at hu
  rw [hm,hb,hL,hσ,hu]

/-- The translated bounded-class load is exactly the dual shift of the
base normalized flux load. -/
theorem cirBochnerTranslatedFluxLoad_intertwines (L σ : W) (f : F) (d : ℝ) :
    cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d =
      (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).compLpL 2 τ
        (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f 0) := by
  let D := cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
  let A (s : ℝ) := cirBochnerTranslatedFluxLoad hν hr j heavy L σ f s
  apply Lp.ext
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j heavy L σ f d,
    cirBochnerTranslatedFluxLoad_ae hν hr j heavy L σ f 0,D.coeFn_compLpL (A 0)] with t h₁ h₀ hD
  change A d t = _ at h₁
  change A 0 t = _ at h₀
  change A d t = (D.compLpL 2 τ (A 0) : Lp Y 2 τ) t
  rw [h₁,hD,h₀,cirPriceShiftTestScore_zero,cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,
    ContinuousLinearMap.id_apply]
  exact (cirPhysicalFluxPairSource_priceShift hν hr j heavy d (L t) (σ t) (f t)).symm

end

end DufetelleMath.MathematicalFinance
