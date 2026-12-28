/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad
import DufetelleMath.MathematicalFinance.CIRCenteredFluxPriceRestriction
import DufetelleMath.MathematicalFinance.CIRStationarySpatialRestriction
import Foundations.Analysis.SmoothClassEvolutionTransport
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Passing translated CIR form and load classes to zero gamma marginal. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 185000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredClassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredClassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirCenteredClassFullFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

noncomputable local instance cirCenteredClassFormGroup {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] : NormedAddCommGroup
      (cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private noncomputable def withBochnerAction {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μt : Measure ℝ) (R : X →L[ℝ] Y) :
    {K : Lp X ⊤ μt →L[ℝ] Lp Y ⊤ μt // ∀ A, K A =ᵐ[μt] fun t => R (A t)} :=
  ⟨R.compLpL ⊤ μt, fun A => R.coeFn_compLpL A⟩

private theorem norm_iteratedDeriv_comp_clm_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X →L[ℝ] Y) (F : ℝ → X) {n : ℕ} (hF : ContDiffAt ℝ n F 0) (hR : ‖R‖ ≤ 1) :
    ‖iteratedDeriv n (fun d => R (F d)) 0‖ ≤ ‖iteratedDeriv n F 0‖ := by
  change ‖iteratedDeriv n (R ∘ F) 0‖ ≤ _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [R.iteratedFDeriv_comp_left hF (show (n : ℕ∞ω) ≤ n from le_rfl)]
  let x := iteratedFDeriv ℝ n F 0 (fun _ => 1)
  change ‖R x‖ ≤ ‖x‖
  exact (R.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg x)).trans_eq (one_mul _))


section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "E" => (V →L[ℝ] V →L[ℝ] ℝ)
local notation "Ec" => (Vc →L[ℝ] Vc →L[ℝ] ℝ)
local notation "S" => (Lp E ⊤ τ : Type)
local notation "Sc" => (Lp Ec ⊤ τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy
local notation "Qc" => cirCenteredGraph_priceShiftDual hν hr j heavy

private noncomputable def bundledCenteredFormRestriction :=
  @withBochnerAction E Ec (cirCenteredClassFullFormGroup ν rate μe) _
    (cirCenteredClassFormGroup hν hr j heavy) _ τ (cirCenteredSpatialRestriction hν hr j heavy)

private noncomputable def centeredFormClassRestriction : S →L[ℝ] Sc :=
  (bundledCenteredFormRestriction (T := T) hν hr j heavy).val

/-- The genuine translated linearized form restricted to the centered
stationary time space. -/
noncomputable def cirCenteredTranslatedBochnerForm (a D c L σ q : W) (d : ℝ) : Sc :=
  centeredFormClassRestriction hν hr j heavy (cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q d)

/-- The translated centered form inherits the smooth raw coefficient paths. -/
theorem contDiff_cirCenteredTranslatedBochnerForm (a D c L σ q : W) (n : ℕ)
    (h : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b)) :
    ContDiff ℝ n (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q) :=
  (centeredFormClassRestriction hν hr j heavy).contDiff.comp
    (contDiff_cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q n h)

/-- Both sides of the physical transposition restrict to centered jets. -/
theorem cirCenteredTranslatedBochnerForm_intertwines (a D c L σ q : W) (d : ℝ) :
    ∀ᵐ t ∂τ, (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q d t).comp (Pc d) =
      (Qc d).comp (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q 0 t) := by
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q
  filter_upwards [(bundledCenteredFormRestriction (T := T) hν hr j heavy).property (A d),
    (bundledCenteredFormRestriction (T := T) hν hr j heavy).property (A 0),
    cirBochnerTranslatedSpatialForm_intertwines hν hr ξ j heavy true a D c L σ q d]
    with t hd h₀ he
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hd' := congrArg (fun form : Ec => form (Pc d u) v) hd
  have h₀' := congrArg (fun form : Ec => form u (cirCenteredGraph_priceShiftAdjoint hν hr j heavy d v)) h₀
  exact hd'.trans ((DFunLike.congr_fun (DFunLike.congr_fun he u.val) v.val).trans h₀'.symm)

/-- The centered class at the origin represents the unshifted physical form. -/
theorem cirCenteredTranslatedBochnerForm_zero_ae (a D c L σ q : W) :
    cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q 0 =ᵐ[τ] fun t =>
      cirCenteredSpatialRestriction hν hr j heavy
        (cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t)) := by
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q 0
  filter_upwards [(bundledCenteredFormRestriction (T := T) hν hr j heavy).property A,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy true a D c L σ q 0] with t hR hA
  have hA' : A t = cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,ite_true] using hA
  exact hR.trans (congrArg (cirCenteredSpatialRestriction hν hr j heavy) hA')

/-- The normalized source restricted to the centered time graph. -/
noncomputable def cirCenteredTranslatedBochnerLoad (L σ : W) (f : F) (d : ℝ) : Lp (Vc →L[ℝ] ℝ) 2 τ :=
  (cirCenteredFluxSourceRestriction hν hr j heavy).compLpL 2 τ (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d)

/-- Smoothness of the physical translated load persists after restriction. -/
theorem contDiff_cirCenteredTranslatedBochnerLoad (L σ : W) (f : F) (n : ℕ)
    (hL : ContDiff ℝ n (fun d => P d L)) (hσ : ContDiff ℝ n (fun d => P d σ))
    (hf : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d f)) :
    ContDiff ℝ n (cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f) :=
  ((cirCenteredFluxSourceRestriction hν hr j heavy).compLpL 2 τ).contDiff.comp
    (contDiff_cirBochnerTranslatedFluxLoad hν hr j heavy L σ f n hL hσ hf)

/-- The centered normalized source path is exactly dual translation of its
base value. -/
theorem cirCenteredTranslatedBochnerLoad_intertwines (L σ : W) (f : F) (d : ℝ) :
    cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f d =
      (Qc d).compLpL 2 τ (cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f 0) := by
  let I := cirCenteredFluxSourceRestriction hν hr j heavy
  let D := cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
  let A := cirBochnerTranslatedFluxLoad hν hr j heavy L σ f
  change I.compLpL 2 τ (A d) = (Qc d).compLpL 2 τ (I.compLpL 2 τ (A 0))
  have he : A d = D.compLpL 2 τ (A 0) := cirBochnerTranslatedFluxLoad_intertwines hν hr j heavy L σ f d
  have hI : I.comp D = (Qc d).comp I := cirCenteredFluxSourceRestriction_comp_priceShift hν hr j heavy d
  have hf := congrArg (fun op : (V →L[ℝ] ℝ) →L[ℝ] Vc →L[ℝ] ℝ => op.compLpL 2 τ (A 0)) hI
  have h₁ := DFunLike.congr_fun (compLpL_comp τ 2 I D) (A 0)
  have h₂ := DFunLike.congr_fun (compLpL_comp τ 2 (Qc d) I) (A 0)
  exact (congrArg (I.compLpL 2 τ) he).trans (h₁.symm.trans (hf.trans h₂))

/-- Restricting the physical form to the centered graph cannot increase
its operator-valued price derivatives. -/
theorem norm_iteratedDeriv_cirCenteredTranslatedBochnerForm_le
    (a D c L σ q : W) (n : ℕ)
    (h : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b)) :
    ‖iteratedDeriv n (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q) 0‖ ≤
      ‖iteratedDeriv n (cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q) 0‖ := by
  let R : S →L[ℝ] Sc := centeredFormClassRestriction (T := T) hν hr j heavy
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q
  have hA : ContDiffAt ℝ n A 0 :=
    (contDiff_cirBochnerTranslatedSpatialForm hν hr ξ j heavy true a D c L σ q n h).contDiffAt
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound R zero_le_one
    intro form
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(bundledCenteredFormRestriction (T := T) hν hr j heavy).property form] with t ht
    change R form t = _ at ht
    rw [ht,one_mul]
    exact cirCenteredSpatialRestriction_norm_le hν hr j heavy (form t)
  exact @norm_iteratedDeriv_comp_clm_le S Sc _ _ _ _ R A n hA hR

/-- The restriction of the normalized flux load to centered tests passes
its price derivative budget to the centered dual class. -/
theorem norm_iteratedDeriv_cirCenteredTranslatedBochnerLoad_le
    (L σ : W) (f : F) (n : ℕ)
    (hL : ContDiff ℝ n (fun d => P d L)) (hσ : ContDiff ℝ n (fun d => P d σ))
    (hf : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d f)) :
    ‖iteratedDeriv n (cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f) 0‖ ≤
      ‖iteratedDeriv n (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f) 0‖ := by
  let R := (cirCenteredFluxSourceRestriction hν hr j heavy).compLpL 2 τ
  let F' := cirBochnerTranslatedFluxLoad hν hr j heavy L σ f
  have hF : ContDiffAt ℝ n F' 0 :=
    (contDiff_cirBochnerTranslatedFluxLoad hν hr j heavy L σ f n hL hσ hf).contDiffAt
  have hR : ‖R‖ ≤ 1 := (cirCenteredFluxSourceRestriction hν hr j heavy).norm_compLpL_le.trans
    (norm_cirCenteredFluxSourceRestriction_le hν hr j heavy)
  exact @norm_iteratedDeriv_comp_clm_le (Lp (V →L[ℝ] ℝ) 2 τ) (Lp (Vc →L[ℝ] ℝ) 2 τ)
    _ _ _ _ R F' n hF hR

end

end DufetelleMath.MathematicalFinance
