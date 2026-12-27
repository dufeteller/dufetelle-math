/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! Strong and square-time price derivatives of a gamma factor moment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFactorMomentTimeJetGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFactorMomentTimeJetSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ 0)
local notation "G" => (zeroTraceTimeGraph («μ» := τ) J 0 : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)
local notation "P" => cirZeroTracePriceShift hν hr j heavy

private theorem clamp_eq_proj_ae (hT : 0 ≤ T) : clampTimeInterval hT =ᵐ[τ] projIcc 0 T hT := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  exact (clampTimeInterval_apply_of_mem hT ht').trans (projIcc_of_mem hT ht').symm

/-- The clamped representative of a continuous original-gamma moment
uniquely identifies the trace on the closed initial interval. -/
private theorem cirMomentTrace_eq_of_ae {hT : 0 < T} {c d : C(Θ,H)}
    (he : (fun t => c (clampTimeInterval hT.le t)) =ᵐ[τ] (fun t => d (clampTimeInterval hT.le t))) : c = d :=
  continuousMap_eq_of_ae_initialTrace hT (((clamp_eq_proj_ae hT.le).fun_comp c).symm.trans
    (he.trans ((clamp_eq_proj_ae hT.le).fun_comp d)))

/-- Matched moment traces for an adjacent pair of strong price derivatives
satisfy the compact weak tests at every time. -/
theorem cirFactorMomentPriceTrace_weakTest (hT : 0 < T) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (u v : G) (hD : HasDerivAt (fun d => P d u) v 0) (c d : C(Θ,H))
    (hc : (fun t => c (clampTimeInterval hT.le t)) =ᵐ[τ]
      fun t => cirClosedEnergyFactorMoment hν hr j heavy hψ 0 (u.val.1 t))
    (hd : (fun t => d (clampTimeInterval hT.le t)) =ᵐ[τ]
      fun t => cirClosedEnergyFactorMoment hν hr j heavy hψ 0 (v.val.1 t))
    (t : Θ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    (∫ x, d t x*φ x) = -(∫ x, c t x*deriv φ x) := by
  have h := exists_cirContinuousFactorMomentDerivativePair hν hr j heavy hT hψ u v hD
  let c₀ := h.choose
  let d₀ := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  have h₀ : c = c₀ := cirMomentTrace_eq_of_ae j (hT := hT) (hc.trans hs.2.2.1.symm)
  have h₁ : d = d₀ := cirMomentTrace_eq_of_ae j (hT := hT) (hd.trans hs.2.2.2.1.symm)
  exact (congrArg (fun z : C(Θ,H) => ∫ x, z t x*φ x) h₁).trans
    ((hs.2.2.2.2.2.2 t φ hφ hC).trans
      (congrArg (fun z : C(Θ,H) => -(∫ x, z t x*deriv φ x)) h₀).symm)

/-- The Bochner norm of a moment of an energy coordinate has the same
center-independent gamma-profile constant as its spatial norm. -/
theorem norm_cirFactorMoment_compLpL_le {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (i : Fin 3)
    (u : Lp V 2 τ) :
    ‖(cirClosedEnergyFactorMoment hν hr j heavy hψ i).compLpL 2 τ u‖ ≤
      Real.sqrt (∫ y, (ψ y)^2 ∂γ)*‖u‖ := by
  let M := cirClosedEnergyFactorMoment hν hr j heavy hψ i
  let K := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
  have hM : ‖M‖ ≤ K := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => by
    have hi := (cirClosedEnergyGraph_component ν rate μ i).le_opNorm z
    have hn := norm_cirClosedEnergyGraph_component_op_le (ν := ν) (rate := rate) («μ» := μ) i
    have he : ‖cirClosedEnergyGraph_component ν rate μ i z‖ ≤ ‖z‖ :=
      hi.trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg z)).trans_eq (one_mul _))
    exact (cirClosedEnergyFactorMoment_norm_le hν hr j heavy hψ i z).trans
      (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  exact ((M.compLpL 2 τ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (M.norm_compLpL_le.trans hM) (norm_nonneg _))

end DufetelleMath.MathematicalFinance
