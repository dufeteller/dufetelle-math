/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDenseTilt

/-! Moving coordinates for the mixed fluxes and corrected price test. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open DufetelleMath.MeasureTheory
open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
variable (α : ℝ) (ha : 0 ≤ α)
local notation "D" => cirPivotInverseTilt hν (rate := rate) j false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr j false α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr j false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr j false (-α)

local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "M" => lpTopMultiplier μe 2
local notation "F" => cirCovarianceFlux hν hr j false
local notation "K" => cirMixedVerticalFlux hν hr j
local notation "δ" => Real.sqrt (rate/ν)
local notation "A[" l "]" => cirEnergyFluxTestCoordinate hν hr j false false
  (Lp.aestronglyMeasurable l) (ae_norm_le_Lp_top l)

theorem cirMixedVerticalFlux_inverseTilt (c d : B) (u : V) :
    K c d (T u) = D (K c d u) := by
  have he := cirMixedVerticalFlux_ae hν hr j c d (T u)
  rw [cirEnergyGraph_inverseTilt_horizontal,cirEnergyGraph_inverseTilt_state] at he
  apply Lp.ext
  filter_upwards [he,cirMixedVerticalFlux_ae hν hr j c d u,
    cirPivotInverseTilt_ae hν j false α ha (X u),
    cirPivotInverseTilt_ae hν j false α ha (S u),
    cirPivotInverseTilt_ae hν j false α ha (K c d u)] with z hz hk hx hs hf
  rw [hz,hx,hs,hf,hk]
  ring

theorem cirMovingCovariance_inverseTilt (u : V) (c : B) (f : H)
    (hf : f =ᵐ[μe] fun z => c z * (1/δ*G u z + (ν-rate*z.2)*S u z/Real.sqrt (rate*z.2/ν))) :
    M c (F (T u)) = D f := by
  have hc : M c (F (T u)) =ᵐ[μe] fun z => c z * F (T u) z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (ae_norm_le_Lp_top c) (F (T u))
  have hg : F (T u) =ᵐ[μe] fun z =>
      (0 : B) z/2*X (T u) z + oneLpTop μe z/δ*Y (T u) z +
        ((0 : B) z*(rate*z.2/ν)+oneLpTop μe z*(ν-rate*z.2))*S (T u) z/Real.sqrt (rate*z.2/ν) :=
    cirLocalHorizontalFlux_ae hν hr j false 0 0 (oneLpTop μe) (T u)
  rw [cirEnergyGraph_inverseTilt_state,cirEnergyGraph_inverseTilt_vertical] at hg
  apply Lp.ext
  filter_upwards [hc,hg,hf,oneLpTop_ae μe,Lp.coeFn_zero ℝ ⊤ μe,
    cirPivotInverseTilt_ae hν j false α ha (S u),
    cirPivotInverseTilt_ae hν j false α ha (G u),
    cirPivotInverseTilt_ae hν j false α ha f] with z h₁ h₂ h₃ ho hz hs hv hd
  rw [h₁,h₂,ho,hz,hs,hv,hd,h₃]
  simp only [Pi.zero_apply]
  ring

theorem cirMovingTest_inverseTilt (l : B) (v : V) : A[l] (T v) = D (A[l] v) := by
  have he (x : V) : A[l] x =ᵐ[μe] fun z => X x z + l z * Real.sqrt (rate*z.2/ν) * S x z :=
    cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable l)
      (ae_norm_le_Lp_top l) x
  have he' := he (T v)
  rw [cirEnergyGraph_inverseTilt_state,cirEnergyGraph_inverseTilt_horizontal] at he'
  apply Lp.ext
  filter_upwards [he',he v,cirPivotInverseTilt_ae hν j false α ha (S v),
    cirPivotInverseTilt_ae hν j false α ha (X v),
    cirPivotInverseTilt_ae hν j false α ha (A[l] v)] with z h₁ h₂ hs hx hd
  rw [h₁,hs,hx,hd,h₂]
  ring

end DufetelleMath.MathematicalFinance
