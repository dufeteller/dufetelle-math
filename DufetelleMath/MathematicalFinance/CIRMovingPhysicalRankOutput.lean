/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankInput

/-! Cancellation of the output tilt on arbitrary weak tests.
Only the factor profiles carry the growing exponential. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ₀ 1

local notation "F[" a "," h "]" => cirMovingPhysicalRank hν hr j heavy s d a h
local notation "D" => cirPivotInverseTilt hν (rate := rate) j heavy α ha
local notation "L[" a "," h "]" => cirMovingRankSection hν hr j heavy a h
local notation "R[" a "," h "]" => cirMovingStateRankLift hν hr j heavy d a h
local notation "Q" => cirMovingRankObservation hν hr j false 0 le_rfl
local notation "P" => cirMovingStateMoment hν hr j false 0 le_rfl

private theorem exp_cancel (y : ℝ) :
    Real.exp ((-α/2)*y) * Real.exp (α*y/2) = 1 := by
  rw [← Real.exp_add,show -α/2*y+α*y/2 = 0 by ring,Real.exp_zero]

theorem cirMovingPhysicalRank_cancel (u : V₀) :
    D (F[α,hb] u) = F[0,by linarith] u := by
  let f := Q (X u)
  let g := P (S u)
  have hc : α < rate := by linarith
  have hz : (0:ℝ) ≤ rate/4 := by linarith
  let a := s.halfMap μe (L[α,hc] f)
  let c := s.halfMap μe (L[0,hr] f)
  apply Lp.ext
  filter_upwards [cirPivotInverseTilt_ae hν j heavy α ha (F[α,hb] u),
    Lp.coeFn_add a (R[α,hb] g),Lp.coeFn_add c (R[0,hz] g),
    s.halfMap_ae μe (L[α,hc] f),s.halfMap_ae μe (L[0,hr] f),
    cirMovingRankSection_ae hν hr j heavy α hc f,cirMovingRankSection_ae hν hr j heavy 0 hr f,
    cirMovingStateRankLift_ae hν hr j heavy d α hb g,
    cirMovingStateRankLift_ae hν hr j heavy d 0 hz g]
      with z h h₀ h₁ a₀' a₁' e₀ e₁ p₀ p₁
  change a z = _ at a₀'
  change c z = _ at a₁'
  rw [h]
  change Real.exp ((-α/2)*z.2)*(a + R[α,hb] g : H) z = (c + R[0,hz] g : H) z
  rw [h₀,h₁,Pi.add_apply,Pi.add_apply,a₀',a₁',e₀,e₁,p₀,p₁]
  simp only [cirMovingRankProfile,cirMovingInverseRankProfile,zero_mul,zero_div,Real.exp_zero,one_mul]
  have he := exp_cancel α z.2
  linear_combination
    (s.a z.1/2*(f z.1*Real.sqrt (rate*z.2/ν)) +
      (ν/2*d.c z.1)*(g z.1*(Real.sqrt (rate*z.2/ν))⁻¹) +
      (d.D z.1-ν/2*d.c z.1)*(g z.1*Real.sqrt (rate*z.2/ν))) * he

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

theorem cirMovingPhysicalRankLoad_cancel (u : V₀) (v : cirClosedEnergyGraph ν rate μe) :
    cirMovingPhysicalRankLoad hν hr j heavy s d α hb u (cirEnergyGraph_inverseTilt hν hr j heavy α ha v) =
      cirMovingRankLoad hν hr j heavy s d 0 le_rfl (by linarith) u v := by
  rw [cirMovingPhysicalRankLoad_apply,cirMovingRankLoad_apply,
    cirEnergyGraph_inverseTilt_horizontal,cirEnergyGraph_inverseTilt_priceCorrection,← map_add,
    cirPivotInverseTilt_symmetric,cirMovingPhysicalRank_cancel,cirMovingPhysicalRank_zero]

end DufetelleMath.MathematicalFinance
