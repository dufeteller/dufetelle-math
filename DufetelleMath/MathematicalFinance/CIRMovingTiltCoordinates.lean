/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltEnergyOperatorNorm
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import DufetelleMath.MathematicalFinance.CIRMovingTimeWindow

/-! Coordinates of the inverse tilt on the fixed energy graph. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open private axis damp slope inverseTilt_graph_ae from
  DufetelleMath.MathematicalFinance.CIRInverseTiltEnergyOperatorNorm

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr j heavy a
local notation "D[" a "," h "]" => cirPivotInverseTilt hν (rate := rate) j heavy a h
local notation "T[" a "," h "]" => cirEnergyGraph_inverseTilt hν hr j heavy a h

variable (α : ℝ) (ha : 0 ≤ α)

theorem cirEnergyGraph_inverseTilt_state (u : V) :
    S (T[α,ha] u) = D[α,ha] (S u) := by
  let v := T[α,ha] u
  let proj := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 0
  apply Lp.ext
  filter_upwards [proj.coeFn_compLpL v.val,proj.coeFn_compLpL u.val,
    inverseTilt_graph_ae hν hr j heavy α ha u,
    cirPivotInverseTilt_ae hν j heavy α ha (S u)] with z hV hU hv hd
  change S v z = proj (v.val z) at hV
  change S u z = proj (u.val z) at hU
  change v.val z = _ at hv
  change S v z = _
  rw [hV,hd,hU,hv,map_add,map_smul]
  have hzero (x : ℝ) : proj (axis x) = 0 := by
    change x * (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 0
    simp
  rw [hzero,add_zero,smul_eq_mul]

theorem cirEnergyGraph_inverseTilt_vertical (u : V) :
    Y (T[α,ha] u) = D[α,ha] (G[α] u) := by
  let v := T[α,ha] u
  let proj := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 2
  apply Lp.ext
  filter_upwards [proj.coeFn_compLpL v.val,proj.coeFn_compLpL u.val,
    inverseTilt_graph_ae hν hr j heavy α ha u,
    cirPivotInverseTilt_ae hν j heavy α ha (G[α] u),
    cirMovingClosedVerticalGradient_ae hν hr j heavy α u,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hV hU hv hd hg hm
  change Y v z = proj (v.val z) at hV
  change Y u z = proj (u.val z) at hU
  change v.val z = _ at hv
  change Y v z = _
  change cirClosedEnergyGraph_hardyMul hν hr j heavy false u z = Real.sqrt z.2 * S u z at hm
  have he (x : ℝ) : proj (axis x) = x := by
    change x * (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = x
    simp
  rw [hV,hd,hg,hU,hv,map_add,map_smul,he,hm,smul_eq_mul]
  change Real.exp (-α/2*z.2)*proj (u.val z) + (-α/2*Real.exp (-α/2*z.2)) * (Real.sqrt z.2*S u z) = _
  ring

theorem cirEnergyGraph_inverseTilt_vertical_test (u : V) :
    G[-α] (T[α,ha] u) = D[α,ha] (Y u) := by
  let v := T[α,ha] u
  apply Lp.ext
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr j heavy (-α) v,
    cirPivotInverseTilt_ae hν j heavy α ha (S u),
    cirPivotInverseTilt_ae hν j heavy α ha (G[α] u),
    cirMovingClosedVerticalGradient_ae hν hr j heavy α u,
    cirPivotInverseTilt_ae hν j heavy α ha (Y u)] with z hv hs hd hg hy
  change G[-α] v z = _
  have hY : Y v = D[α,ha] (G[α] u) := cirEnergyGraph_inverseTilt_vertical hν hr j heavy α ha u
  have hS : S v = D[α,ha] (S u) := cirEnergyGraph_inverseTilt_state hν hr j heavy α ha u
  rw [hv,hY,hS,hd,hs,hg,hy]
  ring

theorem cirEnergyGraph_inverseTilt_priceCorrection {B : ℝ} (d : CIRMovingDriftAt B) (u : V) :
    cirMovingPriceCorrection hν hr j heavy d (T[α,ha] u) =
      D[α,ha] (cirMovingPriceCorrection hν hr j heavy d u) := by
  apply Lp.ext
  filter_upwards [cirMovingPriceCorrection_ae hν hr j heavy d (T[α,ha] u),
    cirMovingPriceCorrection_ae hν hr j heavy d u,cirPivotInverseTilt_ae hν j heavy α ha (S u),
    cirPivotInverseTilt_ae hν j heavy α ha (cirMovingPriceCorrection hν hr j heavy d u)]
    with z hv hu hs hd
  rw [hv,cirEnergyGraph_inverseTilt_state hν hr j heavy α ha u,hs,hd,hu]
  ring

omit [IsLocallyFiniteMeasure μ] in
theorem cirPivotInverseTilt_symmetric (u v : H) :
    inner ℝ u (D[α,ha] v) = inner ℝ (D[α,ha] u) v := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cirPivotInverseTilt_ae hν j heavy α ha v,
    cirPivotInverseTilt_ae hν j heavy α ha u] with z hv hu
  rw [hv,hu,Real.inner_apply,Real.inner_apply]
  ring

end DufetelleMath.MathematicalFinance
