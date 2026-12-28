/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
import DufetelleMath.MathematicalFinance.CIRFactorMultiplier
import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy
import DufetelleMath.MathematicalFinance.CIRPivotFactorMomentTrace
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! The inverse exponential tilt commutes with the horizontal component
of the closed graph. Original-gamma centering kills its inverse moment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

open private damp contDiff_damp norm_damp_le norm_deriv_damp_le from
  DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel
open private factorAxis from DufetelleMath.MathematicalFinance.CIRFactorMultiplier

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1

/-- Removal of half the tilt as a contraction of the stationary pivot. -/
noncomputable def cirPivotInverseTilt (α : ℝ) (hα : 0 ≤ α) : H →L[ℝ] H :=
  boundedRealLpMultiplier (b := fun z : ℝ × ℝ => damp α z.2)
    ((contDiff_damp α).continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (norm_damp_le hν j heavy α hα)

local notation "D[" α "," h "]" => cirPivotInverseTilt hν (rate := rate) j heavy α h

theorem cirPivotInverseTilt_ae (α : ℝ) (hα : 0 ≤ α) (v : H) :
    D[α,hα] v =ᵐ[μ] fun z => Real.exp ((-α/2)*z.2)*v z :=
  boundedRealLpMultiplier_ae (b := fun z : ℝ × ℝ => damp α z.2)
    ((contDiff_damp α).continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (norm_damp_le hν j heavy α hα) v

theorem norm_cirPivotInverseTilt_le (α : ℝ) (hα : 0 ≤ α) : ‖D[α,hα]‖ ≤ 1 :=
  norm_boundedRealLpMultiplier_le (b := fun z : ℝ × ℝ => damp α z.2)
    ((contDiff_damp α).continuous.measurable.comp measurable_snd).aestronglyMeasurable
    zero_le_one (norm_damp_le hν j heavy α hα)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

theorem cirEnergyGraph_inverseTilt_horizontal (α : ℝ) (hα : 0 ≤ α) (u : V) :
    X (cirEnergyGraph_inverseTilt hν hr j heavy α hα u) = D[α,hα] (X u) := by
  let v := cirEnergyGraph_inverseTilt hν hr j heavy α hα u
  let proj := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 1
  apply Lp.ext
  filter_upwards [proj.coeFn_compLpL v.val,proj.coeFn_compLpL u.val,
    cirClosedEnergyGraph_mulFactor_ae hν hr j heavy (damp α) (contDiff_damp α)
      (norm_damp_le hν j heavy α hα) (norm_deriv_damp_le hν j heavy α hα) u,
    cirPivotInverseTilt_ae hν j heavy α hα (X u)] with z hV hU hv hd
  change X v z = proj (v.val z) at hV
  change X u z = proj (u.val z) at hU
  change v.val z = _ at hv
  change X v z = _
  rw [hV,hd,hU,hv,map_add,map_smul]
  have hzero (x : ℝ) : proj (factorAxis x) = 0 := by
    change x * (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0
    simp
  rw [hzero,add_zero,smul_eq_mul]

theorem cirMovingCentered_inverseMoment_eq_zero (α : ℝ) (hα : 0 ≤ α) (u : V)
    (hu : cirMovingCenteredObservation hν hr j heavy α hα u = 0) :
    cirPivotFactorPairing hν hr j heavy (cirGammaInverseSqrt_memLp hν hr)
      (D[α,hα] (X u)) = 0 := by
  have hm := (cirConstantMarginalProjection_apply_eq_zero_iff hν hr j heavy
    (cirEnergyGraph_inverseTilt hν hr j heavy α hα u)).mp hu
  rw [← cirEnergyGraph_inverseTilt_horizontal hν hr j heavy α hα u,
    cirPivotFactorPairing_component]
  exact cirClosedEnergyCentered_inverseMoment_eq_zero hν hr j heavy _ hm

end DufetelleMath.MathematicalFinance
