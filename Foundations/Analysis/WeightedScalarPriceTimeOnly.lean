/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeConstant
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Spatially constant scalar fields with arbitrary continuous time values. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ w)
variable [IsFiniteMeasure ((volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ w))]
variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J[" n "]" => weightedScalarPriceJet hw hp n

/-- The order-zero value of a continuous scalar time path is constant in space,
and its mixed time norm has the exact elementary time factor. -/
theorem exists_weightedScalarPriceTimeJet_of_time (f : C(Θ,ℝ)) :
    ∃ U : weightedScalarPriceTimeJet hw hp hT s,
      ‖U‖ ≤ max 1 (Real.sqrt T)*(‖f‖*‖Lp.const 2 μ (1 : ℝ)‖) ∧
      ∀ t, ((U.val.1 t).val 0 : Lp ℝ 2 μ) =ᵐ[volume] fun _ => f t := by
  let G := weightedScalarPriceJet_constant hw hp s 1
  let W := weightedScalarPriceJet_constant hw hp (s+1) 1
  let R := weightedScalarPriceJet_restrict hw hp (Nat.le_succ s)
  let M := ‖Lp.const 2 μ (1 : ℝ)‖
  have hG : ‖G‖ = M := norm_weightedScalarPriceJet_constant hw hp s 1
  have hW : ‖W‖ = M := norm_weightedScalarPriceJet_constant hw hp (s+1) 1
  have hR : R W = G := by
    apply weightedScalarPriceJet_value_injective hw hp s
    have he : (R W).val 0 = W.val 0 := rfl
    exact he.trans ((weightedScalarPriceJet_constant_value hw hp (s+1) 1).trans
      (weightedScalarPriceJet_constant_value hw hp s 1).symm)
  let u : C(Θ,J[s]) := ⟨fun t => f t • G, f.continuous.smul continuous_const⟩
  let z : C(Θ,J[s+1]) := ⟨fun t => f t • W, f.continuous.smul continuous_const⟩
  have hP (t : Θ) : ‖z t‖ ≤ ‖f‖*M := by
    change ‖f t • W‖ ≤ _
    rw [norm_smul,hW]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg _)
  have hBound : 0 ≤ ‖f‖*M := mul_nonneg (norm_nonneg f) (norm_nonneg _)
  let Z (t : ℝ) : J[s+1] := z (clampTimeInterval hT t)
  have hZ : MemLp Z 2 τ := MemLp.of_bound
    ((z.continuous.comp ((clampTimeInterval hT).continuous)).aestronglyMeasurable) _
    (ae_of_all _ fun t => hP _)
  let v := hZ.toLp Z
  have hMatch : ∀ᵐ t ∂τ, u (clampTimeInterval hT t) = R (v t) := by
    filter_upwards [hZ.coeFn_toLp] with t ht
    have hZR (r : Θ) : R (z r) = u r := by
      change R (f r • W) = f r • G
      rw [map_smul,hR]
    exact (hZR (clampTimeInterval hT t)).symm.trans (congrArg R ht).symm
  let U : weightedScalarPriceTimeJet hw hp hT s := ⟨(u,v),(mem_timeContinuousImageGraph_iff hT R _ _).mpr hMatch⟩
  have hu : ‖u‖ ≤ ‖f‖*M := (ContinuousMap.norm_le _ hBound).mpr fun t => by
    change ‖f t • G‖ ≤ _
    rw [norm_smul,hG]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg _)
  have hV : ‖v‖ ≤ Real.sqrt T*(‖f‖*M) := by
    have hB : ∀ᵐ t ∂τ, ‖v t‖ ≤ ‖f‖*M := (hZ.coeFn_toLp).mono fun t ht =>
      (congrArg norm ht).le.trans (hP _)
    have hτ : (τ).real univ = T := by
      rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT]
    have h := Lp.norm_le_of_ae_bound hBound hB
    change ‖v‖ ≤ (τ).real univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (‖f‖*M) at h
    rw [hτ,show ((2 : ℝ≥0∞).toReal)⁻¹ = (1/2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow] at h
    exact h
  have hU : ‖U‖ ≤ max 1 (Real.sqrt T)*(‖f‖*M) := by
    change max ‖u‖ ‖v‖ ≤ _
    exact max_le (hu.trans (le_mul_of_one_le_left hBound (le_max_left _ _)))
      (hV.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hBound))
  refine ⟨U,hU,fun t => ?_⟩
  have he : ((U.val.1 t).val 0 : Lp ℝ 2 μ) = f t • Lp.const 2 μ (1 : ℝ) := by
    change f t • G.val 0 = _
    rw [weightedScalarPriceJet_constant_value]
  rw [he]
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  filter_upwards [hAC.ae_eq (Lp.coeFn_smul (f t) (Lp.const 2 μ (1 : ℝ))),
    hAC.ae_eq (Lp.coeFn_const (p := 2) («μ» := μ) (c := (1 : ℝ)))] with x he hc
  simp only [he,Pi.smul_apply,hc,Function.const_apply,smul_eq_mul,mul_one]

end DufetelleMath.Analysis
