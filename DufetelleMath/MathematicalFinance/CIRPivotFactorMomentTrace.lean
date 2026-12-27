/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets
import Foundations.Analysis.ZeroTracePivotTraceMap

/-! Continuous original-gamma moments of stationary CIR time-graph states. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirMomentTraceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMomentTraceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Hprice" => (Lp ℝ 2 w : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

/-- Pair a scalar pivot field with a square-integrable original-gamma
factor profile, using the same price weight as the graph. -/
noncomputable def cirPivotFactorPairing {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) : H →L[ℝ] Hprice := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith : 0 < ν) hr
  have hμ : Measure.prod w γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  exact (productL2FactorPairing w hψ).comp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ)

omit [IsLocallyFiniteMeasure μe] in
/-- The factor-pairing constant is its original-gamma square norm and
is independent of the localization center. -/
theorem norm_cirPivotFactorPairing_le {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) :
    ‖cirPivotFactorPairing hν hr j heavy hψ‖ ≤ Real.sqrt (∫ y, (ψ y)^2 ∂γ) := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith : 0 < ν) hr
  have hμ : Measure.prod w γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let A : H →L[ℝ] Lp ℝ 2 (Measure.prod w γ) := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  let P := productL2FactorPairing w hψ
  have hA : ‖A‖ ≤ 1 := by
    simpa only [A,ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ)
  change ‖P.comp A‖ ≤ _
  simpa only [mul_one] using (P.opNorm_comp_le A).trans
    (mul_le_mul (norm_productL2FactorPairing_le w hψ) hA (norm_nonneg A) (Real.sqrt_nonneg _))

/-- On physical jets the pivot pairing agrees with the existing moment. -/
theorem cirPivotFactorPairing_component {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (i : Fin 3) (u : V) :
    cirPivotFactorPairing hν hr j heavy hψ (cirClosedEnergyGraph_component ν rate μe i u) =
      cirClosedEnergyFactorMoment hν hr j heavy hψ i u := rfl

/-- The physical gamma moment of the zero-trace evolution has a continuous
price pivot representative with a center-independent bound. -/
theorem exists_cirZeroTraceFactorMoment (hT : 0 ≤ T) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : G) :
    ∃ c : C(Icc (0 : ℝ) T,Hprice), c ⟨0,le_rfl,hT⟩ = 0 ∧
      (fun t => c (clampTimeInterval hT t)) =ᵐ[τ]
        (fun t => cirClosedEnergyFactorMoment hν hr j heavy hψ 0 (u.val.1 t)) ∧
      ‖c‖ ≤ (Real.sqrt 2*Real.sqrt (∫ y, (ψ y)^2 ∂γ))*‖u‖ := by
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup := inferInstanceAs
    (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μe))
  let U : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let Q := @zeroTracePivotTrace V H N I U _ _ _ T hT S
  let g := Q u
  let M := cirPivotFactorPairing hν hr j heavy hψ
  let f : C(Icc (0 : ℝ) T,Hprice) := ⟨fun t => M (g t), M.continuous.comp g.continuous⟩
  have hs := @zeroTracePivotTrace_spec V H N I U _ _ _ T hT S u
  have h₀ : g ⟨0,le_rfl,hT⟩ = 0 := hs.1
  have hG : (g,u.val.1) ∈ timeContinuousImageGraph hT S := hs.2.1
  have he := (mem_timeContinuousImageGraph_iff hT S g u.val.1).mp hG
  have hf₀ : f ⟨0,le_rfl,hT⟩ = 0 := (congrArg M h₀).trans (map_zero M)
  have hf : (fun t => f (clampTimeInterval hT t)) =ᵐ[τ]
      (fun t => cirClosedEnergyFactorMoment hν hr j heavy hψ 0 (u.val.1 t)) := he.mono fun t ht =>
    (congrArg M ht).trans (cirPivotFactorPairing_component hν hr j heavy hψ 0 (u.val.1 t))
  have hM : ‖M‖ ≤ Real.sqrt (∫ y, (ψ y)^2 ∂γ) := norm_cirPivotFactorPairing_le hν hr j heavy hψ
  have hQ : ‖Q‖ ≤ Real.sqrt 2 := @norm_zeroTracePivotTrace_le V H N I U _ _ _ T hT S
  refine ⟨f,hf₀,hf,(ContinuousMap.norm_le _ (by positivity)).mpr ?_⟩
  intro t
  have hg : ‖g t‖ ≤ Real.sqrt 2*‖u‖ := (ContinuousMap.norm_coe_le_norm g t).trans
    ((Q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg u)))
  exact ((M.le_opNorm (g t)).trans (mul_le_mul hM hg (norm_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)

end

end DufetelleMath.MathematicalFinance
