/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The operator-norm product rule for a normalized CIR energy form. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirDerivativeGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirDerivativeGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirDerivativeFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section HilbertPairing

variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable local instance fluxPairFormNormedGroup :
    NormedAddCommGroup (U →L[ℝ] U →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private noncomputable def fluxPairForm (F X : U →L[ℝ] H) : U →L[ℝ] U →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ U H ℝ).flip X).comp (innerSL ℝ)).comp F

private theorem norm_fluxPairForm_le (F X : U →L[ℝ] H) :
    ‖fluxPairForm F X‖ ≤ ‖F‖*‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖⟪F u,X v⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖F u‖*‖X v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖F‖*‖u‖)*(‖X‖*‖v‖) :=
      mul_le_mul (F.le_opNorm u) (X.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem fluxPairForm_bilinear :
    IsBoundedBilinearMap ℝ (fun p : (U →L[ℝ] H) × (U →L[ℝ] H) => fluxPairForm p.1 p.2) := by
  refine ⟨?_,?_,?_,?_,⟨1,zero_lt_one,?_⟩⟩
  · intro F G X
    ext u v : 2
    exact inner_add_left (F u) (G u) (X v)
  · intro c F X
    ext u v : 2
    exact real_inner_smul_left (F u) (X v) c
  · intro F X Y
    ext u v : 2
    exact inner_add_right (F u) (X v) (Y v)
  · intro c F X
    ext u v : 2
    exact real_inner_smul_right (F u) (X v) c
  · intro F X
    simpa only [one_mul] using norm_fluxPairForm_le F X

/-- Pair a normalized spatial flux with a normalized test coordinate. -/
noncomputable def energyFluxPairCLM :
    (U →L[ℝ] H) →L[ℝ] (U →L[ℝ] H) →L[ℝ] U →L[ℝ] U →L[ℝ] ℝ :=
  @IsBoundedBilinearMap.toContinuousLinearMap ℝ _ (U →L[ℝ] H) _ _ (U →L[ℝ] H) _ _
    (U →L[ℝ] U →L[ℝ] ℝ) fluxPairFormNormedGroup.toSeminormedAddCommGroup _ _ fluxPairForm_bilinear

theorem energyFluxPairCLM_apply (F X : U →L[ℝ] H) (u v : U) :
    energyFluxPairCLM (U := U) (H := H) F X u v = ⟪F u,X v⟫_ℝ := rfl

private theorem hasDerivAt_fluxPairForm
    {F X : ℝ → U →L[ℝ] H} {F' X' : U →L[ℝ] H} {h : ℝ}
    (hF : HasDerivAt F F' h) (hX : HasDerivAt X X' h) :
    HasDerivAt (fun d => fluxPairForm (F d) (X d))
      (fluxPairForm F' (X h)+fluxPairForm (F h) X') h := by
  have hPair := fluxPairForm_bilinear (U := U) (H := H)
  have hp := @IsBoundedBilinearMap.hasFDerivAt ℝ _ (U →L[ℝ] H) _ _ (U →L[ℝ] H) _ _
    (U →L[ℝ] U →L[ℝ] ℝ) fluxPairFormNormedGroup _ _ hPair (F h,X h)
  have hd := @HasFDerivAt.comp_hasDerivAt ℝ _ ((U →L[ℝ] H) × (U →L[ℝ] H)) _ _
    (U →L[ℝ] U →L[ℝ] ℝ) fluxPairFormNormedGroup _ _ _ h _ _ hp (hF.prodMk hX)
  change HasDerivAt (fun d => fluxPairForm (F d) (X d))
    (fluxPairForm (F h) X'+fluxPairForm F' (X h)) h at hd
  rw [add_comm (fluxPairForm (F h) X') (fluxPairForm F' (X h))] at hd
  exact hd

private theorem hasDerivAt_fluxPairForm_add
    {F G X Y : ℝ → U →L[ℝ] H} {F' G' X' Y' : U →L[ℝ] H} {h : ℝ}
    (hF : HasDerivAt F F' h) (hG : HasDerivAt G G' h)
    (hX : HasDerivAt X X' h) (hY : HasDerivAt Y Y' h) :
    HasDerivAt (fun d => fluxPairForm (F d) (X d)+fluxPairForm (G d) (Y d))
      ((fluxPairForm F' (X h)+fluxPairForm G' (Y h))+
        (fluxPairForm (F h) X'+fluxPairForm (G h) Y')) h := by
  have hA : HasDerivAt (fun d => fluxPairForm (F d) (X d))
      (fluxPairForm F' (X h)+fluxPairForm (F h) X') h := hasDerivAt_fluxPairForm hF hX
  have hB : HasDerivAt (fun d => fluxPairForm (G d) (Y d))
      (fluxPairForm G' (Y h)+fluxPairForm (G h) Y') h := hasDerivAt_fluxPairForm hG hY
  have hSum := @HasDerivAt.fun_add ℝ _ (U →L[ℝ] U →L[ℝ] ℝ) fluxPairFormNormedGroup _ _ _ _ _ h hA hB
  have he : (fluxPairForm F' (X h)+fluxPairForm (F h) X')+
      (fluxPairForm G' (Y h)+fluxPairForm (G h) Y') =
        (fluxPairForm F' (X h)+fluxPairForm G' (Y h))+(fluxPairForm (F h) X'+fluxPairForm (G h) Y') := by abel
  rw [he] at hSum
  exact hSum

end HilbertPairing

section

variable {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]

local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)

/-- The operator-norm derivative has one term for differentiating each
normalized flux and each of its weighted test coordinates. -/
theorem hasDerivAt_cirEnergyFluxForm
    {F G X Y : ℝ → V →L[ℝ] H} {F' G' X' Y' : V →L[ℝ] H} {h : ℝ}
    (hF : HasDerivAt F F' h) (hG : HasDerivAt G G' h)
    (hX : HasDerivAt X X' h) (hY : HasDerivAt Y Y' h) :
    HasDerivAt (fun d => cirEnergyFluxForm (F d) (G d) (X d) (Y d))
      (cirEnergyFluxForm F' G' (X h) (Y h)+cirEnergyFluxForm (F h) (G h) X' Y') h :=
  hasDerivAt_fluxPairForm_add hF hG hX hY

end

end DufetelleMath.MathematicalFinance
