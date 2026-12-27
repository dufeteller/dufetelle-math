/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicDiffusionEnergyGraph
import DufetelleMath.MathematicalFinance.TangentTorusCurrents
import DufetelleMath.MathematicalFinance.TangentWeightedBalance

/-! The constant reference used to start the periodic tangent continuation. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The unit-periodic reference `(p,a,η,v,ρ,b) = (1,1,1,1,0,0)` of
Recalibration LSV V13, Theorem 4.2. -/
def tangentContinuationAnchorData : TorusLSVData where
  Lx := 1
  Ly := 1
  hLx := zero_lt_one
  hLy := zero_lt_one
  p := fun _ => 1
  V := fun _ => 1
  rho := fun _ => 0
  a := fun _ => 1
  eta := fun _ => 1
  b := fun _ => 0
  sp := contDiff_const
  sV := contDiff_const
  srho := contDiff_const
  sa := contDiff_const
  seta := contDiff_const
  sb := contDiff_const
  pp := fun _ => zero_lt_one
  pV := fun _ => zero_lt_one
  pa := fun _ => zero_lt_one
  peta := fun _ => zero_lt_one
  per_p := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_V := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_rho := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_a := fun _ => rfl
  per_eta := fun _ => rfl
  per_b := fun _ => rfl

private theorem unit_marginal_one (x : ℝ) : marginal 1 (fun _ => 1) x = 1 := by
  simp [marginal]

private theorem anchor_price_current (u : ℝ × ℝ → ℝ) :
    tangentPriceCurrent tangentContinuationAnchorData u = fun z => (partialX u z + u z) / 2 := by
  let d := tangentContinuationAnchorData
  have hw : d.aw = fun _ => 1 := by
    funext z
    simp [d, tangentContinuationAnchorData, TorusLSVData.aw, TorusLSVData.w, TorusLSVData.M,
      TorusLSVData.r, TorusLSVData.q, unit_marginal_one]
  have hk : tangentMomentKernel d.Ly d.p d.V = fun _ => 0 := by
    funext z
    simp [d, tangentContinuationAnchorData, tangentMomentKernel, classicalConditionalMoment,
      unit_marginal_one]
  have hC : tangentMixedMultiplier d = fun _ => 0 := by
    funext z
    simp [d, tangentContinuationAnchorData, tangentMixedMultiplier]
  have hT : tangentDiagonalProfile d.Ly d.aw d.p (tangentMomentKernel d.Ly d.p d.V) u = u := by
    funext z
    simp [hw, hk, tangentDiagonalProfile, tangentMomentDirection, marginal]
  have hS : tangentCrossedProfile d.Ly (tangentMixedMultiplier d) d.p
      (tangentMomentKernel d.Ly d.p d.V) u = fun _ => 0 := by
    funext z
    simp [hC, tangentCrossedProfile]
  funext z
  change (partialX _ z + _) / 2 + partialY _ z = _
  rw [hT,hS]
  simp [partialY]

private theorem anchor_factor_current (u : ℝ × ℝ → ℝ) :
    tangentFactorCurrent tangentContinuationAnchorData u = fun z => partialY u z / 2 := by
  funext z
  simp [tangentFactorCurrent, tangentContinuationAnchorData]

/-- The physical reference price current is the heat current plus the
constant price drift. -/
theorem tangentPriceCurrent_continuationAnchor (u : ℝ × ℝ → ℝ) :
    tangentPriceCurrent tangentContinuationAnchorData u =
      fun z => (partialX u z + u z) / 2 :=
  anchor_price_current u

/-- The physical reference factor current is the heat current. -/
theorem tangentFactorCurrent_continuationAnchor (u : ℝ × ℝ → ℝ) :
    tangentFactorCurrent tangentContinuationAnchorData u = fun z => partialY u z / 2 :=
  anchor_factor_current u

/-- The bounded negative spatial generator at the continuation reference. -/
noncomputable def tangentContinuationAnchorForm : periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1 :=
  periodicConstantDiffusionForm 1 1 (1 / 2) (1 / 2) 0

private theorem anchor_inner_of_smooth {F G : ℝ × ℝ → ℝ}
    (cF : Continuous F) (cG : Continuous G) :
    let mF := continuous_memLp_periodicRectangle 1 1 cF
    let mG := continuous_memLp_periodicRectangle 1 1 cG
    ⟪mF.toLp F,mG.toLp G⟫_ℝ = ∫ z, G z * F z ∂rectangleMeasure 1 1 := by
  intro mF mG
  rw [L2.inner_def]
  have e : (cellMeasure 1).prod (cellMeasure 1) = rectangleMeasure 1 1 := by
    rw [normalized_rectangle_measure]
    simp
  rw [← e]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp mF,MemLp.coeFn_toLp mG] with z hF hG
  rw [hF,hG,Real.inner_apply,mul_comm]

/-- On smooth unit-periodic perturbations and tests, the constant diffusion
form is exactly the negative divergence of the physical tangent currents. -/
theorem tangentContinuationAnchorForm_on_smooth (u v : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v) (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    tangentContinuationAnchorForm (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent tangentContinuationAnchorData u) z +
        partialY (tangentFactorCurrent tangentContinuationAnchorData u) z) ∂rectangleMeasure 1 1) := by
  let d := tangentContinuationAnchorData
  let X := tangentPriceCurrent d u
  let Y := tangentFactorCurrent d u
  have pU : PeriodicXY u d.Lx d.Ly := pu
  obtain ⟨_,_,⟨sX,pX⟩,sY,pY⟩ := tangent_torus_current_regularity d u su pU
  rw [tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one v X Y sv sX sY pv pX pY]
  change _ = -( -(∫ z, partialX v z * X z ∂rectangleMeasure 1 1) - ∫ z, partialY v z * Y z ∂rectangleMeasure 1 1)
  have cux := (smooth_partialX u su).continuous
  have cuy := (smooth_partialY u su).continuous
  have cvx := (smooth_partialX v sv).continuous
  have cvy := (smooth_partialY v sv).continuous
  have i (F G : ℝ × ℝ → ℝ) (cF : Continuous F) (cG : Continuous G) :
      Integrable (fun z => F z * G z) (rectangleMeasure 1 1) :=
    continuous_rect_integrable 1 1 (fun x y => F (x,y) * G (x,y)) (cF.mul cG)
  have ix : (∫ z, partialX v z * X z ∂rectangleMeasure 1 1) =
      (1 / 2 : ℝ) * ((∫ z, partialX v z * partialX u z ∂rectangleMeasure 1 1) +
        ∫ z, partialX v z * u z ∂rectangleMeasure 1 1) := by
    calc
      _ = ∫ z, (1 / 2 : ℝ) * (partialX v z * partialX u z + partialX v z * u z) ∂rectangleMeasure 1 1 := by
        congr 1
        funext z
        change partialX v z * tangentPriceCurrent d u z = _
        rw [anchor_price_current]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add (i _ _ cvx cux) (i _ _ cvx su.continuous)]
  have iy : (∫ z, partialY v z * Y z ∂rectangleMeasure 1 1) =
      (1 / 2 : ℝ) * ∫ z, partialY v z * partialY u z ∂rectangleMeasure 1 1 := by
    rw [← integral_const_mul]
    congr 1
    funext z
    change partialY v z * tangentFactorCurrent d u z = _
    rw [anchor_factor_current]
    ring
  rw [ix,iy,tangentContinuationAnchorForm,periodicConstantDiffusionForm_apply]
  simp only [zero_mul,zero_add]
  let U := smoothPeriodicSobolevTest u su pu
  let V := smoothPeriodicSobolevTest v sv pv
  have ex : ⟪U.val.2.1,V.val.2.1⟫_ℝ = ∫ z, partialX v z * partialX u z ∂rectangleMeasure 1 1 :=
    anchor_inner_of_smooth cux cvx
  have ey : ⟪U.val.2.2,V.val.2.2⟫_ℝ = ∫ z, partialY v z * partialY u z ∂rectangleMeasure 1 1 :=
    anchor_inner_of_smooth cuy cvy
  have e₀ : ⟪U.val.1,V.val.2.1⟫_ℝ = ∫ z, partialX v z * u z ∂rectangleMeasure 1 1 :=
    anchor_inner_of_smooth su.continuous cvx
  rw [ex,ey,e₀]
  ring

/-- The exact constant-reference equation has an energy solution for every
Bochner L²(H⁻¹) source, with zero trace and all periodic H¹ tests. -/
theorem exists_tangent_continuation_anchor_energy {T : ℝ} (hT : 0 ≤ T)
    (f : ℝ → periodicSobolevHminusOne 1 1) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ (u : ℝ → PeriodicRectangleL2 1 1) (g : ℝ → periodicSobolevH1 1 1),
      ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ MemLp g 2 μ ∧
      (∀ᵐ s ∂μ, (g s).val.1 = u s) ∧ MemLp (fun s => f s - tangentContinuationAnchorForm (g s)) 2 μ ∧
      ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 1 1,
        ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (f s - tangentContinuationAnchorForm (g s)) v :=
  exists_periodic_diffusion_energy zero_lt_one zero_lt_one hT _ _ (by norm_num) f hf

/-- At the V13 reference the actual zero-trace parabolic operator is a
bounded linear isomorphism on the Bochner energy space. -/
theorem tangentContinuationAnchorOperator_isInvertible {T : ℝ} (hT : 0 ≤ T) :
    (periodicEnergyOperator (T := T) tangentContinuationAnchorForm).IsInvertible :=
  periodic_diffusionEnergyOperator_isInvertible zero_lt_one zero_lt_one hT _ _ (by norm_num)

end DufetelleMath.MathematicalFinance
