/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCollectedMarginalForm
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm

/-! The essentially bounded full CIR form on Bochner time classes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullBochnerFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullBochnerFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFullBochnerFormOperatorGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "R" => ContinuousLinearMap.id ℝ V-P

private noncomputable def withBochnerEndomorphism {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (μt : Measure ℝ) (L : X →L[ℝ] X) :
    {K : Lp X ⊤ μt →L[ℝ] Lp X ⊤ μt // ∀ A, K A =ᵐ[μt] fun t => L (A t)} :=
  ⟨L.compLpL ⊤ μt, fun A => L.coeFn_compLpL A⟩

private noncomputable def cirFullFormClassPrecompose (D : V →L[ℝ] V) :=
  @withBochnerEndomorphism (V →L[ℝ] Y) (cirFullBochnerFormOperatorGroup ν rate μe) _ τ
    ((ContinuousLinearMap.compL ℝ V V Y).flip D)

/-- The full Bochner operator takes the linearized current on centered
states and the local current on the factor-constant lift. -/
noncomputable def cirFullLinearizedBochnerSpatialForm (a b c L q : W) : Lp (V →L[ℝ] Y) ⊤ τ :=
  (cirFullFormClassPrecompose (T := T) j R).val
    (cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q 0)+
  (cirFullFormClassPrecompose (T := T) j P).val
    (cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0)

/-- The full Bochner class agrees almost everywhere with the physical
spatial form on all light energy states. -/
theorem cirFullLinearizedBochnerSpatialForm_ae (a b c L q : W) :
    cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q =ᵐ[τ] fun t =>
      cirFullLinearizedSpatialForm hν hr j ξ (a t) (b t) (c t) (L t) (q t) := by
  let C := cirFullFormClassPrecompose (T := T) j R
  let M := cirFullFormClassPrecompose (T := T) j P
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q 0
  let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0
  let F := C.val A
  let G := M.val B₀
  filter_upwards [Lp.coeFn_add F G,C.property A,M.property B₀,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j false true a b c L 0 q 0,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j false false a b c L 0 q 0,
    Lp.coeFn_zero B ⊤ τ] with t hs hF hG hA hB hzero
  change (F+G : Lp (V →L[ℝ] Y) ⊤ τ) t = _
  change F t = _ at hF
  change G t = _ at hG
  change A t = _ at hA
  change B₀ t = _ at hB
  change (0 : W) t = 0 at hzero
  have hA' : A t = cirLinearizedSpatialForm hν hr ξ j false (a t) (b t) (c t) (L t) 0 (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,hzero,ite_true] using hA
  have hB' : B₀ t = cirLocalSpatialForm hν hr ξ j false (a t) (b t) (c t) (L t) 0 (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,hzero,Bool.false_eq_true,ite_false] using hB
  have hF' : F t = (A t).comp R := hF
  have hG' : G t = (B₀ t).comp P := hG
  calc
    _ = F t+G t := hs
    _ = (A t).comp R+(B₀ t).comp P := congrArg₂ (fun X Z : V →L[ℝ] Y => X+Z) hF' hG'
    _ = _ := congrArg₂ (fun X Z : V →L[ℝ] Y => X.comp R+Z.comp P) hA' hB'

end DufetelleMath.MathematicalFinance
