/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceAdjointCoordinates
import DufetelleMath.MathematicalFinance.CIRPriceShiftFlux

/-! Exact transposition of both stationary physical CIR spatial forms. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "T" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy
local notation "W" => cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy
local notation "shift" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy
local notation "score" => cirPriceShiftTestScore hν hr j h heavy

include hν hr in
omit [IsLocallyFiniteMeasure μ] in
private theorem inner_priceShift_pairing (f f' g g' : H)
    (hf : f' =ᵐ[μ] fun z => f (z.1+h,z.2))
    (hg : g' =ᵐ[μ] fun z => cirPriceShiftWeight j h z.1*g (z.1-h,z.2)) :
    ⟪f',g⟫_ℝ = ⟪f,g'⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  calc
    (∫ z, f' z*g z ∂μ) = ∫ z, f (z.1+h,z.2)*g z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf] with z hz
      rw [hz]
    _ = ∫ z, f z*(cirPriceShiftWeight j h z.1*g (z.1-h,z.2)) ∂μ :=
      cirEnergy_integral_priceShift (lt_trans zero_lt_one hν) hr j h heavy f g
    _ = ∫ z, f z*g' z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg] with z hz
      rw [hz]

private noncomputable def cirPriceShiftCoordinate (vertical : Bool) (b : B) : V →L[ℝ] H :=
  cirEnergyFluxTestCoordinate hν hr j heavy vertical (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)

private noncomputable def cirPriceShiftReaction (b : B) : V →L[ℝ] H :=
  (lpTopMultiplier μ 2 b).comp (cirClosedEnergyGraph_component ν rate μ 0)

private theorem cirPriceShiftReaction_ae (b : B) (u : V) :
    cirPriceShiftReaction (ν := ν) (rate := rate) j heavy (shift b) (T u) =ᵐ[μ]
      fun z => cirPriceShiftReaction (ν := ν) (rate := rate) j heavy b u (z.1+h,z.2) := by
  let hν₀ := lt_trans zero_lt_one hν
  let P := cirPriceShiftReaction (ν := ν) (rate := rate) j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j h heavy
  have hP (a : B) (v : V) : P a v =ᵐ[μ] fun z => a z*S v z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable a) (ae_norm_le_Lp_top a) (S v)
  filter_upwards [hP (shift b) (T u),q.ae_eq_comp (hP b u),
    cirPriceShiftCoefficient_ae hν₀ hr j h heavy b,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 0 u] with z h₀ h₁ hb hS
  change P b u (z.1+h,z.2) = b (z.1+h,z.2)*S u (z.1+h,z.2) at h₁
  change S (T u) z = S u (z.1+h,z.2) at hS
  rw [h₀,h₁,hb,hS]

private theorem cirPriceShiftVerticalFlux_ae (b : ℝ) (u : V) :
    b • cirClosedEnergyGraph_component ν rate μ 2 (T u) =ᵐ[μ]
      fun z => (b • cirClosedEnergyGraph_component ν rate μ 2 u : H) (z.1+h,z.2) := by
  let hν₀ := lt_trans zero_lt_one hν
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j h heavy
  filter_upwards [Lp.coeFn_smul b (Y (T u)),q.ae_eq_comp (Lp.coeFn_smul b (Y u)),
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 2 u] with z h₀ h₁ hY
  change (b • Y u : H) (z.1+h,z.2) = b • Y u (z.1+h,z.2) at h₁
  change Y (T u) z = Y u (z.1+h,z.2) at hY
  rw [h₀,Pi.smul_apply,h₁,hY]

private theorem cirPriceShift_spatialPairings
    (F F' : V →L[ℝ] H) (L σ q : B) (ξ : ℝ) (u v : V)
    (hF : F' (T u) =ᵐ[μ] fun z => F u (z.1+h,z.2)) :
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
    let X := cirPriceShiftCoordinate hν hr j heavy false
    let Y := cirPriceShiftCoordinate hν hr j heavy true
    let R := cirPriceShiftReaction (ν := ν) (rate := rate) j heavy
    ⟪F' (T u),X (score false L) v⟫_ℝ+⟪G (T u),Y (score true σ) v⟫_ℝ+
        (⟪R (shift q) (T u),S v⟫_ℝ+⟪(0 : H),0⟫_ℝ) =
      ⟪F u,X L (W v)⟫_ℝ+⟪G u,Y σ (W v)⟫_ℝ+
        (⟪R q u,S (W v)⟫_ℝ+⟪(0 : H),0⟫_ℝ) := by
  intro S G X Y R
  rw [inner_priceShift_pairing hν hr j h heavy (F u) (F' (T u)) (X (score false L) v) (X L (W v)) hF
      (cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae hν hr j h heavy false L v),
    inner_priceShift_pairing hν hr j h heavy (G u) (G (T u)) (Y (score true σ) v) (Y σ (W v))
      (cirPriceShiftVerticalFlux_ae hν hr j h heavy (ξ^2/2) u)
      (cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae hν hr j h heavy true σ v),
    inner_priceShift_pairing hν hr j h heavy (R q u) (R (shift q) (T u)) (S v) (S (W v))
      (cirPriceShiftReaction_ae hν hr j h heavy q u)
      (cirClosedEnergyGraph_priceShiftAdjoint_state_ae hν hr j h heavy v)]

/-- The local physical form with translated coefficients pairs the
translated state exactly as the original form pairs the adjoint test. -/
theorem cirLocalSpatialForm_priceShift (ξ : ℝ) (a D c L σ q : B) (u v : V) :
    cirLocalSpatialForm hν hr ξ j heavy (shift a) (shift D) (shift c)
        (score false L) (score true σ) (shift q) (T u) v =
      cirLocalSpatialForm hν hr ξ j heavy a D c L σ q u (W v) :=
  cirPriceShift_spatialPairings hν hr j h heavy
    (cirLocalHorizontalFlux hν hr j heavy a D c)
    (cirLocalHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c)) L σ q ξ u v
    (cirLocalHorizontalFlux_priceShift_ae hν hr j h heavy a D c u)

/-- The form including the original gamma rank-one correction has the
same exact price transposition on the closed graph. -/
theorem cirLinearizedSpatialForm_priceShift (ξ : ℝ) (a D c L σ q : B) (u v : V) :
    cirLinearizedSpatialForm hν hr ξ j heavy (shift a) (shift D) (shift c)
        (score false L) (score true σ) (shift q) (T u) v =
      cirLinearizedSpatialForm hν hr ξ j heavy a D c L σ q u (W v) :=
  cirPriceShift_spatialPairings hν hr j h heavy
    (cirLinearizedHorizontalFlux hν hr j heavy a D c)
    (cirLinearizedHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c)) L σ q ξ u v
    (cirLinearizedHorizontalFlux_priceShift_ae hν hr j h heavy a D c u)

end

end DufetelleMath.MathematicalFinance
