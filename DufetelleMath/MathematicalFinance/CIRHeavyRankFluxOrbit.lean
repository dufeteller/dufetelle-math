/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankBochnerFlux
import DufetelleMath.MathematicalFinance.CIRHeavyRankPriceShift
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad

/-! Smooth transport of the heavy normalized source from light states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2060000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirRankOrbitGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankOrbitGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "I" => ContinuousLinearMap.inl ℝ H H

/-- The rank correction of the heavy equation is a horizontal flux pair. -/
noncomputable def cirBochnerHeavyRankFluxPair (a D c : W) (u : U) : F :=
  (I).compLpL 2 τ (cirBochnerHeavyRankFlux hν hr j a D c u)

/-- The heavy rank correction has identically zero vertical flux. -/
theorem cirBochnerHeavyRankFluxPair_ae (a D c : W) (u : U) :
    cirBochnerHeavyRankFluxPair hν hr j a D c u =ᵐ[τ] fun t =>
      (cirLightToHeavyPhysicalRankFlux hν hr j (a t) (D t) (c t) (u t),0) := by
  let r := cirBochnerHeavyRankFlux hν hr j a D c u
  filter_upwards [(I).coeFn_compLpL r,cirBochnerHeavyRankFlux_ae hν hr j a D c u] with t hp hr'
  change cirBochnerHeavyRankFluxPair hν hr j a D c u t = I (r t) at hp
  change r t = _ at hr'
  rw [hp,hr']
  rfl


/-- Translation of the heavy rank pair is obtained by translating the
light state and the three heavy coefficients before forming the current. -/
theorem cirBochnerHeavyRankFluxPair_priceShift (a D c : W) (u : U) (d : ℝ) :
    cirBochnerHeavyRankFluxPair hν hr j (S d a) (S d D) (S d c) ((P d).compLpL 2 τ u) =
      cirBochnerPriceShiftFluxPair hν hr j true d (cirBochnerHeavyRankFluxPair hν hr j a D c u) := by
  let f := cirBochnerHeavyRankFluxPair hν hr j a D c u
  let M := cirPriceShiftFluxPair hν hr j d true
  let M₀ := cirPriceShiftLp (E := ℝ) (lt_trans zero_lt_one hν) hr j d true
  let u' := (P d).compLpL 2 τ u
  apply Lp.ext
  filter_upwards [cirBochnerHeavyRankFluxPair_ae hν hr j (S d a) (S d D) (S d c) u',
    cirBochnerHeavyRankFluxPair_ae hν hr j a D c u,M.coeFn_compLpL f,
    cirBochnerPriceShiftCoefficient_ae hν hr j true d a,cirBochnerPriceShiftCoefficient_ae hν hr j true d D,
    cirBochnerPriceShiftCoefficient_ae hν hr j true d c,(P d).coeFn_compLpL u] with t h₁ h₀ hf ha hD hc hu
  change f t = _ at h₀
  change (M.compLpL 2 τ f) t = M (f t) at hf
  change u' t = _ at hu
  change cirBochnerHeavyRankFluxPair hν hr j (S d a) (S d D) (S d c) u' t = _ at h₁
  change cirBochnerHeavyRankFluxPair hν hr j (S d a) (S d D) (S d c) u' t = (M.compLpL 2 τ f) t
  rw [h₁,hf,h₀,ha,hD,hc,hu]
  let r := cirLightToHeavyPhysicalRankFlux hν hr j (a t) (D t) (c t) (u t)
  have he := Lp.ext ((cirLightToHeavyPhysicalRankFlux_priceShift_ae hν hr j d (a t) (D t) (c t) (u t)).trans
    (cirPriceShiftLp_ae (lt_trans zero_lt_one hν) hr j d true r).symm)
  change (_, (0 : H)) = (M₀ r,M₀ 0)
  rw [he,map_zero]

/-- The heavy rank pair has the common price regularity of the light
state and heavy coefficient jets. -/
theorem contDiff_cirBochnerHeavyRankFluxPairOrbit (a D c : W) (u : U) {n : ℕ∞ω}
    (ha : ContDiff ℝ n (fun d => S d a)) (hD : ContDiff ℝ n (fun d => S d D))
    (hc : ContDiff ℝ n (fun d => S d c)) (hu : ContDiff ℝ n (fun d => (P d).compLpL 2 τ u)) :
    ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j true d
      (cirBochnerHeavyRankFluxPair hν hr j a D c u)) := by
  simp_rw [← cirBochnerHeavyRankFluxPair_priceShift hν hr j a D c u]
  exact ((I).compLpL 2 τ).contDiff.comp (contDiff_cirBochnerHeavyRankFlux hν hr j ha hD hc hu)

end DufetelleMath.MathematicalFinance
