/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTimeWeakTests
import DufetelleMath.MathematicalFinance.CIRPivotFactorMomentTrace
import Foundations.Analysis.ContinuousInitialTraceEquality

/-! The continuous price traces of variable gamma moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirVariableMomentTraceGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableMomentTraceSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Pivot" => (Lp ℝ 2 μ : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- Pair the gamma profile and the physical pivot in their respective square norms. -/
noncomputable def cirVariableGammaPivotPairing : A →L[ℝ] Pivot →L[ℝ] H := by
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  let F := (Lp ℝ 2 ((w).prod γ) : Type)
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R : Pivot →L[ℝ] F := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  exact ((ContinuousLinearMap.compL ℝ Pivot F H).flip R).comp (productL2FactorPairingBilinear w γ)

omit [IsLocallyFiniteMeasure μ] in
theorem cirVariableGammaPivotPairing_apply (a : A) :
    cirVariableGammaPivotPairing hν hr j heavy a = cirPivotFactorPairing hν hr j heavy (Lp.memLp a) := rfl

omit [IsLocallyFiniteMeasure μ] in
theorem norm_cirVariableGammaPivotPairing_le : ‖cirVariableGammaPivotPairing hν hr j heavy‖ ≤ 1 := by
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  let F := (Lp ℝ 2 ((w).prod γ) : Type)
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R : Pivot →L[ℝ] F := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  have hR : ‖R‖ ≤ 1 := by
    simpa only [R,ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ)
  let M := productL2FactorPairingBilinear w γ
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  have hA : ‖M a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using M.le_of_opNorm_le (norm_productL2FactorPairingBilinear_le w γ) a
  change ‖(M a).comp R‖ ≤ 1*‖a‖
  exact ((M a).opNorm_comp_le R).trans
    ((mul_le_mul hA hR (norm_nonneg _) (norm_nonneg _)).trans_eq (by simp))

/-- The factor-pairing trace is continuous if both its profile and pivot
are continuous in their square norms. -/
noncomputable def cirVariableGammaMomentTrace (a : C(Θ,A)) (u : C(Θ,Pivot)) : C(Θ,H) :=
  let P := cirVariableGammaPivotPairing hν hr j heavy
  ⟨fun t => P (a t) (u t),(P.continuous.comp a.continuous).clm_apply u.continuous⟩

omit [IsLocallyFiniteMeasure μ] in
theorem norm_cirVariableGammaMomentTrace_le (a : C(Θ,A)) (u : C(Θ,Pivot)) :
    ‖cirVariableGammaMomentTrace hν hr j heavy a u‖ ≤ ‖a‖*‖u‖ := by
  let P := cirVariableGammaPivotPairing hν hr j heavy
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t => ?_
  have hA : ‖P (a t)‖ ≤ ‖a‖ := by
    refine (P.le_opNorm _).trans (?_ : ‖P‖*‖a t‖ ≤ ‖a‖)
    exact (mul_le_mul_of_nonneg_right (norm_cirVariableGammaPivotPairing_le hν hr j heavy) (norm_nonneg _)).trans
      ((one_mul _).le.trans (ContinuousMap.norm_coe_le_norm a t))
  exact ((P (a t)).le_opNorm _).trans
    (mul_le_mul hA (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) (norm_nonneg _))

/-- The continuous moment trace agrees with the variable-profile Bochner
moment under the original time-graph representative identities. -/
theorem cirVariableGammaMomentTrace_bochner_ae (hT : 0 ≤ T)
    (a : C(Θ,A)) (b : Lp A ⊤ τ) (u : timeContinuousImageGraph hT S)
    (ha : (fun t => a (clampTimeInterval hT t)) =ᵐ[τ] b) :
    (fun t => cirVariableGammaMomentTrace hν hr j heavy a u.val.1 (clampTimeInterval hT t)) =ᵐ[τ]
      cirVariableGammaMomentTime hν hr j heavy 0 b u.val.2 := by
  have hTrace := (mem_timeContinuousImageGraph_iff hT S u.val.1 u.val.2).mp u.prop
  let P := cirVariableGammaPivotPairing hν hr j heavy
  filter_upwards [hTrace,ha,cirVariableGammaMomentTime_ae hν hr j heavy 0 b u.val.2] with t hu ht hm
  change P (a (clampTimeInterval hT t)) (u.val.1 (clampTimeInterval hT t)) = _
  have hFirst : P (a (clampTimeInterval hT t)) (u.val.1 (clampTimeInterval hT t)) =
      P (b t) (u.val.1 (clampTimeInterval hT t)) :=
    congrArg (fun c : A => P c (u.val.1 (clampTimeInterval hT t))) ht
  have hSecond : P (b t) (u.val.1 (clampTimeInterval hT t)) = P (b t) (S (u.val.2 t)) :=
    congrArg (P (b t)) hu
  have hPair : P (b t) = cirPivotFactorPairing hν hr j heavy (Lp.memLp (b t)) :=
    cirVariableGammaPivotPairing_apply hν hr j heavy (b t)
  exact hFirst.trans (hSecond.trans ((congrArg (fun L : Pivot →L[ℝ] H => L (S (u.val.2 t))) hPair).trans
    ((cirPivotFactorPairing_component hν hr j heavy (Lp.memLp (b t)) 0 (u.val.2 t)).trans hm.symm)))

/-- The weak price test for the variable-profile moment holds at every
date of the continuous physical traces. -/
theorem cirVariableGammaMomentTrace_weakTest (hT : 0 < T) (a : C(Θ,A)) (b : Lp A ⊤ τ)
    (u v : timeContinuousImageGraph hT.le S)
    (ha : (fun t => a (clampTimeInterval hT.le t)) =ᵐ[τ] b)
    (hWeak : ∀ test : cirInteriorTests,
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ v.val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ u.val.2)
    (hSmooth : ∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ b t =ᵐ[γ] ψ)
    (t : Θ) (φ : ScalarPriceTest) :
    let U := cirVariableGammaMomentTrace hν hr j heavy a u.val.1
    let V := cirVariableGammaMomentTrace hν hr j heavy a v.val.1
    (∫ x, V t x*φ.val x) = -(∫ x, U t x*deriv φ.val x) := by
  intro U V
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _
  have hPairing : ∃ L : H →L[ℝ] ℝ, ∀ z : H, L z = ∫ x, z x*φ.val x :=
    exists_weightedPriceTestPairing hw hp φ.prop.1.continuous φ.prop.2
  obtain ⟨L,hL⟩ := hPairing
  have hDerivative : ∃ R : H →L[ℝ] ℝ, ∀ z : H, R z = ∫ x, z x*deriv φ.val x :=
    exists_weightedPriceTestPairing hw hp ((contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous) φ.prop.2.deriv
  obtain ⟨R,hR⟩ := hDerivative
  let f : C(Θ,ℝ) := ⟨fun t => L (V t),L.continuous.comp V.continuous⟩
  let g : C(Θ,ℝ) := ⟨fun t => -R (U t),(R.continuous.comp U.continuous).neg⟩
  have hEq : (fun r => f (projIcc 0 T hT.le r)) =ᵐ[τ] fun r => g (projIcc 0 T hT.le r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      cirVariableGammaMomentTrace_bochner_ae hν hr j heavy hT.le a b u ha,
      cirVariableGammaMomentTrace_bochner_ae hν hr j heavy hT.le a b v ha,
      cirVariableGammaMomentTime_weakTests_ae hν hr j heavy b u.val.2 v.val.2 hWeak hSmooth]
      with r htDomain hU hV hTests
    have hr' : r ∈ Icc 0 T := Ioc_subset_Icc_self htDomain
    have hTime := (projIcc_of_mem hT.le hr').trans (clampTimeInterval_apply_of_mem hT.le hr').symm
    change L (V (projIcc 0 T hT.le r)) = -R (U (projIcc 0 T hT.le r))
    let mv := cirVariableGammaMomentTime hν hr j heavy 0 b v.val.2 r
    let mu := cirVariableGammaMomentTime hν hr j heavy 0 b u.val.2 r
    calc
      L (V (projIcc 0 T hT.le r)) = L (V (clampTimeInterval hT.le r)) :=
        congrArg (fun q : Θ => L (V q)) hTime
      _ = L mv := congrArg (fun z : H => L z) hV
      _ = (∫ x, mv x*φ.val x) := hL mv
      _ = -(∫ x, mu x*deriv φ.val x) := hTests φ
      _ = -R mu := congrArg Neg.neg ((hR mu).symm)
      _ = -R (U (clampTimeInterval hT.le r)) :=
        (congrArg (fun z : H => -R z) hU).symm
      _ = -R (U (projIcc 0 T hT.le r)) :=
        (congrArg (fun q : Θ => -R (U q)) hTime).symm
  have ht := congrArg (fun P : C(Θ,ℝ) => P t) (continuousMap_eq_of_ae_initialTrace hT hEq)
  exact (hL _).symm.trans (ht.trans (congrArg Neg.neg (hR _)))

end DufetelleMath.MathematicalFinance
