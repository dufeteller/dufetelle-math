/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily
import Foundations.Analysis.BoundedBochnerPair
import Foundations.Analysis.BochnerLoadClassSmooth
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth dependence of physical flux loads on bounded score classes. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFluxClassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFluxClassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirFluxClassOperatorGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      ((Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "X" => (H × H)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "A" => (X →L[ℝ] Y)

/-- The score-dependent part of the normalized physical flux load is a
bounded linear map of its two score fields. -/
noncomputable def cirFluxPairScoreMap : (B × B) →L[ℝ] A := by
  let P (b : B × B) := cirPhysicalFluxPairSource hν hr j heavy b.1 b.2
  let L := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let σ := cirFluxTestScoreCoefficientMap hν hr j heavy true
  let D (b : B × B) := P b-P 0
  have hD (b : B × B) (f : X) (v : V) : D b f v = ⟪f.1,L b.1 v⟫_ℝ+⟪f.2,σ b.2 v⟫_ℝ := by
    let X₀ := cirClosedEnergyGraph_component ν rate μe 1
    let Y₀ := cirClosedEnergyGraph_component ν rate μe 2
    change (⟪f.1,(X₀+L b.1) v⟫_ℝ+⟪f.2,(Y₀+σ b.2) v⟫_ℝ)-
      (⟪f.1,(X₀+L 0) v⟫_ℝ+⟪f.2,(Y₀+σ 0) v⟫_ℝ) = _
    simp only [map_zero,add_zero,add_apply,inner_add_right]
    abel
  let M : (B × B) →ₗ[ℝ] A :=
    { toFun := D
      map_add' := by
        intro b c
        apply ContinuousLinearMap.ext
        intro f
        apply ContinuousLinearMap.ext
        intro v
        simp only [hD,add_apply,Prod.fst_add,Prod.snd_add,map_add,inner_add_right]
        abel
      map_smul' := by
        intro k b
        apply ContinuousLinearMap.ext
        intro f
        apply ContinuousLinearMap.ext
        intro v
        simp only [hD,smul_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,real_inner_smul_right,
          smul_eq_mul,mul_add] }
  refine M.mkContinuous (‖L‖+‖σ‖) fun b => ?_
  change ‖P b-P 0‖ ≤ _
  have he := norm_cirPhysicalFluxPairSource_sub_le hν hr j heavy 0 b.1 0 b.2
  change ‖P b-P 0‖ ≤ ‖L‖*‖b.1-0‖+‖σ‖*‖b.2-0‖ at he
  rw [sub_zero,sub_zero] at he
  refine he.trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (ContinuousLinearMap.opNorm_nonneg L))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (ContinuousLinearMap.opNorm_nonneg σ))

private noncomputable def fluxScoreMapOnTime (M : (B × B) →L[ℝ] A) :
    Lp (B × B) ⊤ τ →L[ℝ] Lp A ⊤ τ :=
  @ContinuousLinearMap.compLpL ℝ (B × B) A _ ⊤ τ _ (cirFluxClassOperatorGroup ν rate μe)
    ℝ ℝ _ _ _ _ (RingHom.id ℝ) _ _ M

private theorem fluxScoreMapOnTime_ae (M : (B × B) →L[ℝ] A) (b : Lp (B × B) ⊤ τ) :
    fluxScoreMapOnTime j heavy M b =ᵐ[τ] fun t => M (b t) := by
  unfold fluxScoreMapOnTime
  exact @ContinuousLinearMap.coeFn_compLpL ℝ (B × B) A _ ⊤ τ _ (cirFluxClassOperatorGroup ν rate μe)
    ℝ ℝ _ _ _ _ (RingHom.id ℝ) _ _ M b

/-- The physical flux-load operator from a bounded class of score pairs. -/
noncomputable def cirFluxSourceOperatorClass (b : Lp (B × B) ⊤ τ) : Lp A ⊤ τ :=
  let C := cirPhysicalFluxPairSource hν hr j heavy 0 0
  boundedBochnerConstant τ C+
    fluxScoreMapOnTime j heavy (cirFluxPairScoreMap hν hr j heavy) b

/-- The score class of a physical load evaluates to its usual representative. -/
theorem cirFluxSourceOperatorClass_ae (b : Lp (B × B) ⊤ τ) :
    cirFluxSourceOperatorClass hν hr j heavy b =ᵐ[τ] fun t =>
      cirPhysicalFluxPairSource hν hr j heavy (b t).1 (b t).2 := by
  let C := cirPhysicalFluxPairSource hν hr j heavy 0 0
  let M := cirFluxPairScoreMap hν hr j heavy
  let D := boundedBochnerConstant τ C
  let E := fluxScoreMapOnTime j heavy M b
  filter_upwards [Lp.coeFn_add D E,boundedBochnerConstant_ae τ C,
    fluxScoreMapOnTime_ae j heavy M b] with t hs hd he
  change (D+E : Lp A ⊤ τ) t = _
  change D t = C at hd
  change E t = _ at he
  rw [hs,Pi.add_apply,hd,he]
  change C+(cirPhysicalFluxPairSource hν hr j heavy (b t).1 (b t).2-C) = _
  exact add_sub_cancel ..

/-- A smooth path of bounded score classes acting on a smooth path of flux
pairs gives a dual Bochner load of the same regularity. -/
theorem contDiffAt_cirBochnerFluxLoadOfClass {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P → Lp (B × B) ⊤ τ} {f : P → Lp X 2 τ} {n : ℕ∞ω} {d : P}
    (hb : ContDiffAt ℝ n b d) (hf : ContDiffAt ℝ n f d) :
    ContDiffAt ℝ n (fun t => lpTopOperatorFamily τ 2 (cirFluxSourceOperatorClass hν hr j heavy (b t)) (f t)) d := by
  let C := cirPhysicalFluxPairSource hν hr j heavy 0 0
  let D := boundedBochnerConstant τ C
  let K := fluxScoreMapOnTime (T := T) j heavy (cirFluxPairScoreMap hν hr j heavy)
  have hD : ContDiffAt ℝ n (fun _ : P => D) d := contDiffAt_const
  have hK : ContDiffAt ℝ n (fun t => K (b t)) d := K.contDiff.contDiffAt.comp d hb
  have hE : ContDiffAt ℝ n (fun t => cirFluxSourceOperatorClass hν hr j heavy (b t)) d := hD.add hK
  exact @contDiffAt_lpTopOperatorFamily_apply ℝ X Y P _ τ _ _ _ _ _ _ 2 _ _ _ n d hE hf

end

end DufetelleMath.MathematicalFinance
