/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import DufetelleMath.MathematicalFinance.TangentCoefficientContinuity
import DufetelleMath.MathematicalFinance.TangentMarginalWeakForm
import Foundations.Analysis.TimeEnergyOperator

/-! The physical tangent forms on the common zero-trace time-energy graph. -/

open LSV MeasureTheory Set
open scoped NNReal ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

set_option maxHeartbeats 350000

private abbrev Sobolev := periodicSobolevH1 1 1
private abbrev Dual := Sobolev →L[ℝ] ℝ
private abbrev SpatialForm := Sobolev →L[ℝ] Dual
private abbrev UnitTimeMeasure (T : ℝ) := volume.restrict (Ioc 0 T)
private abbrev UnitMass : SpatialForm := periodicSobolevMass 1 1
private abbrev UnitEnergyGraph (T : ℝ) :=
  Analysis.zeroTraceTimeGraph (μ := UnitTimeMeasure T) (H := Sobolev) (E := Dual) UnitMass 0
private abbrev UnitRectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

local instance timeSpatialFormNorm : NormedAddCommGroup SpatialForm :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ Sobolev (Sobolev →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section Parameterized

variable {P : Type*} [TopologicalSpace P] {T : ℝ}
    (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥UnitRectangle =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))

private def cylinderSpatialForm : C(P × ↥(Icc 0 T), SpatialForm) :=
  ⟨fun p => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc p),
    continuous_tangentSpatialOperatorPath d hc⟩

/-- The spatial form along a parameterized time path. Outside the physical
time interval, extend the endpoint forms constantly. -/
def tangentSpatialTimePath (hT : 0 ≤ T) (p : P) : BoundedContinuousFunction ℝ SpatialForm :=
  Analysis.compactTimeOperatorPath (H := Sobolev) (V := Dual) hT (cylinderSpatialForm d hc) p

/-- The time paths vary continuously in the uniform operator norm. -/
theorem continuous_tangentSpatialTimePath (hT : 0 ≤ T) : Continuous (tangentSpatialTimePath d hc hT) := by
  have h := Analysis.continuous_compactTimeOperatorPath (H := Sobolev) (V := Dual) hT (cylinderSpatialForm d hc)
  exact h

/-- On the smooth core the extended form is the negative physical generator
at the clamped time. This gives the original generator on the physical interval. -/
theorem tangentSpatialTimePath_on_smooth_clamped (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (p : P) (t : ℝ) (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    let ref := d (p, Analysis.clampTimeInterval hT t)
    tangentSpatialTimePath d hc hT p t (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent ref u) z + partialY (tangentFactorCurrent ref u) z)
        ∂rectangleMeasure 1 1) := by
  let a := (p, Analysis.clampTimeInterval hT t)
  rw [tangentSpatialTimePath, Analysis.compactTimeOperatorPath_apply]
  exact tangentSpatialOperatorFromCoefficients_on_smooth _ (d a) (hx a) (hy a)
    (tangentCoefficientPath_eq_on_rectangle d hc a) u v su sv pu pv

/-- On the closed cylinder the time path realizes the generator of the
original reference data, including at the two endpoint times. -/
theorem tangentSpatialTimePath_on_smooth (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (p : P) (t : ℝ) (ht : t ∈ Icc 0 T) (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    let ref := d (p, ⟨t, ht⟩)
    tangentSpatialTimePath d hc hT p t (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent ref u) z + partialY (tangentFactorCurrent ref u) z)
        ∂rectangleMeasure 1 1) := by
  simpa only [Analysis.clampTimeInterval_apply_of_mem hT ht] using
    tangentSpatialTimePath_on_smooth_clamped d hc hT hx hy p t u v su sv pu pv

private theorem spatialForm_eq_of_eq_smooth (A B : SpatialForm)
    (h : ∀ u v su sv pu pv,
      A (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      B (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv)) : A = B := by
  let j := smoothPeriodicSobolevLinearJet 1 1
  have dense : DenseRange j := denseRange_smoothPeriodicSobolevLinearJet 1 1
  apply ContinuousLinearMap.ext
  have eq : (fun u : Sobolev => A u) = fun u => B u := by
    apply dense.equalizer A.continuous B.continuous
    funext u
    change A (j u) = B (j u)
    apply ContinuousLinearMap.ext
    have testEq : (fun v : Sobolev => A (j u) v) = fun v => B (j u) v := by
      apply dense.equalizer (A (j u)).continuous (B (j u)).continuous
      funext v
      exact h u.val v.val u.prop.1 v.prop.1 u.prop.2 v.prop.2
    exact congrFun testEq
  exact congrFun eq

/-- If the data are the continuation reference at every time, the bounded
path equals the constant anchor form on the whole Sobolev space. -/
theorem tangentSpatialTimePath_eq_anchor (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    {p₀ : P} (hstart : ∀ t, d (p₀, t) = tangentContinuationAnchorData) :
    tangentSpatialTimePath d hc hT p₀ = BoundedContinuousFunction.const ℝ tangentContinuationAnchorForm := by
  apply BoundedContinuousFunction.ext
  intro t
  apply spatialForm_eq_of_eq_smooth
  intro u v su sv pu pv
  rw [BoundedContinuousFunction.const_apply, tangentContinuationAnchorForm_on_smooth]
  simpa only [hstart] using tangentSpatialTimePath_on_smooth_clamped d hc hT hx hy p₀ t u v su sv pu pv

private def unitTimeEnergyOperator {T : ℝ} (A : BoundedContinuousFunction ℝ SpatialForm) :=
  Analysis.timeEnergyOperatorPath (H := Sobolev) (V := Dual) (μ := UnitTimeMeasure T) UnitMass 0 A

/-- The physical forms act on the same zero-trace graph for every parameter. -/
def tangentParabolicFamily (hT : 0 ≤ T) (p : P) :
    UnitEnergyGraph T →L[ℝ] Lp Dual 2 (UnitTimeMeasure T) :=
  unitTimeEnergyOperator (T := T) (tangentSpatialTimePath d hc hT p)

/-- The parabolic operators vary continuously in operator norm. -/
theorem continuous_tangentParabolicFamily (hT : 0 ≤ T) : Continuous (tangentParabolicFamily d hc hT) := by
  have h := Analysis.continuous_timeEnergyOperatorPath (H := Sobolev) (V := Dual) (μ := UnitTimeMeasure T) UnitMass 0
  have hu : Continuous (unitTimeEnergyOperator (T := T)) := h
  exact hu.comp (continuous_tangentSpatialTimePath d hc hT)

/-- Almost everywhere in time, the parabolic operator is the time derivative
plus the spatial form evaluated at the current value coordinate. -/
theorem tangentParabolicFamily_coe (hT : 0 ≤ T) (p : P) (u : UnitEnergyGraph T) :
    tangentParabolicFamily d hc hT p u =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => tangentSpatialTimePath d hc hT p t (u.val.1 t) + u.val.2 t := by
  let A : BoundedContinuousFunction ℝ SpatialForm := tangentSpatialTimePath d hc hT p
  change unitTimeEnergyOperator (T := T) A u =ᵐ[UnitTimeMeasure T] fun t => A t (u.val.1 t) + u.val.2 t
  have aux := @Analysis.timeEnergyOperatorPath_coe Sobolev Dual
    (inferInstanceAs (NormedAddCommGroup Sobolev)) (inferInstanceAs (NormedSpace ℝ Sobolev))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (UnitTimeMeasure T) inferInstance inferInstance UnitMass 0 A
  exact aux u

/-- The reference point is the previously certified constant diffusion with
drift, as an equality on the full time-energy graph. -/
theorem tangentParabolicFamily_anchor (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    {p₀ : P} (hstart : ∀ t, d (p₀, t) = tangentContinuationAnchorData) :
    tangentParabolicFamily d hc hT p₀ = periodicEnergyOperator tangentContinuationAnchorForm := by
  have hpath := tangentSpatialTimePath_eq_anchor d hc hT hx hy hstart
  have hconst := Analysis.timeEnergyOperatorPath_const (H := Sobolev) (V := Dual) (μ := UnitTimeMeasure T)
    UnitMass 0 tangentContinuationAnchorForm
  calc
    _ = unitTimeEnergyOperator (T := T) (BoundedContinuousFunction.const ℝ tangentContinuationAnchorForm) :=
      congrArg (unitTimeEnergyOperator (T := T)) hpath
    _ = _ := hconst

set_option maxHeartbeats 2000000 in
/-- A uniform energy lower bound along a preconnected physical path suffices
to invert every member of that path. The reference inverse is constructed
by the periodic constant-coefficient problem. -/
theorem tangentParabolicFamily_isInvertible_of_uniform_bound [PreconnectedSpace P] (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    {p₀ : P} (hstart : ∀ t, d (p₀, t) = tangentContinuationAnchorData) (C : ℝ≥0)
    (hbound : ∀ p (u : UnitEnergyGraph T), ‖u‖ ≤ (C : ℝ) * ‖tangentParabolicFamily d hc hT p u‖) (p : P) :
    (tangentParabolicFamily d hc hT p).IsInvertible := by
  let X := UnitEnergyGraph T
  let Y := Lp Dual 2 (UnitTimeMeasure T)
  let B : P → X →L[ℝ] Y := tangentParabolicFamily d hc hT
  have cX : CompleteSpace X := completeSpace_periodicEnergyGraph 1 1 T
  have cY : CompleteSpace Y := inferInstanceAs (CompleteSpace (Lp (Sobolev →L[ℝ] ℝ) 2 (UnitTimeMeasure T)))
  have hB : Continuous B := continuous_tangentParabolicFamily d hc hT
  have he : B p₀ = periodicEnergyOperator (T := T) tangentContinuationAnchorForm :=
    tangentParabolicFamily_anchor d hc hT hx hy hstart
  have hAnchor := tangentContinuationAnchorOperator_isInvertible (T := T) hT
  have h₀ : (B p₀).IsInvertible :=
    (congrArg (fun A : X →L[ℝ] Y => A.IsInvertible) he).mpr hAnchor
  have inv := @Analysis.isInvertible_of_uniform_bound ℝ X Y P inferInstance
    (inferInstanceAs (NormedAddCommGroup X)) (inferInstanceAs (NormedSpace ℝ X)) cX
    (inferInstanceAs (NormedAddCommGroup Y)) (inferInstanceAs (NormedSpace ℝ Y)) cY
    inferInstance inferInstance B hB C hbound p₀ h₀ p
  exact inv

/-- The factor-marginal weak equation of each form along a time path only
uses the projected value. Clamping retains this property at the endpoints. -/
theorem tangentSpatialTimePath_comp_fibreProjection (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (p : P) (t : ℝ) :
    periodicSobolevFibreDualProjection.comp (tangentSpatialTimePath d hc hT p t) =
      (periodicSobolevFibreDualProjection.comp (tangentSpatialTimePath d hc hT p t)).comp
        periodicSobolevFibreProjection := by
  let a := (p, Analysis.clampTimeInterval hT t)
  let c := tangentCoefficientPath d hc a
  change periodicSobolevFibreDualProjection.comp (tangentSpatialOperatorFromCoefficients c) =
    (periodicSobolevFibreDualProjection.comp (tangentSpatialOperatorFromCoefficients c)).comp
      periodicSobolevFibreProjection
  exact tangentSpatialOperator_comp_fibreProjection c (d a) (hx a) (hy a)
    (tangentCoefficientPath_eq_on_rectangle d hc a)

set_option maxHeartbeats 1200000 in
/-- The projected parabolic operator on the zero-trace graph uses only the
projected value and derivative coordinates. -/
theorem tangentParabolicFamily_comp_fibreProjection (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (p : P) :
    (periodicLpFibreDualProjection T).comp (tangentParabolicFamily d hc hT p) =
      ((periodicLpFibreDualProjection T).comp (tangentParabolicFamily d hc hT p)).comp
        (periodicEnergyFibreProjection T) := by
  let _ : CompleteSpace Dual := inferInstanceAs (CompleteSpace (Sobolev →L[ℝ] ℝ))
  let A := tangentSpatialTimePath d hc hT p
  let P₀ := periodicSobolevFibreProjection
  let Q : Dual →L[ℝ] Dual := periodicSobolevFibreDualProjection
  have hA (t : ℝ) (u : Sobolev) : Q (A t (P₀ u)) = Q (A t u) :=
    (DFunLike.congr_fun (tangentSpatialTimePath_comp_fibreProjection d hc hT hx hy p t) u).symm
  have h := @Analysis.timeEnergyOperatorPath_comp_graphProjection Sobolev Dual
    (inferInstanceAs (NormedAddCommGroup Sobolev)) (inferInstanceAs (NormedSpace ℝ Sobolev))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (UnitTimeMeasure T) inferInstance inferInstance inferInstance UnitMass 0 A P₀ Q
    periodicSobolevMass_comp_periodicSobolevFibreProjection periodicSobolevFibreDualProjection_idempotent hA
  exact h

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted price marginal of an arbitrary zero-trace perturbation
satisfies a Bochner H¹ estimate with the projected source. The constants
use the ellipticity of `a/2` and the bound of `(aₓ + a)/2`. -/
theorem norm_tangentParabolicFamily_marginal_value_le (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (p : P)
    {m K : ℝ} (hm : 0 < m)
    (ha : ∀ t : ↥(Icc 0 T), ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (d (p, t)).a x / 2)
    (hb : ∀ t : ↥(Icc 0 T), ∀ x ∈ Icc (0 : ℝ) 1, |(deriv (d (p, t)).a x + (d (p, t)).a x) / 2| ≤ K)
    (u : UnitEnergyGraph T) :
    ‖(periodicEnergyFibreProjection T u).val.1‖ ≤
      (Real.exp ((m + K ^ 2 / m) * T) / (m / 2)) *
        ‖periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)‖ := by
  let μ : Measure ℝ := UnitTimeMeasure T
  let U := periodicEnergyFibreProjection T u
  let F := periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)
  let A := tangentSpatialTimePath d hc hT p
  let Q : Dual →L[ℝ] Dual := periodicSobolevFibreDualProjection
  let data (t : ℝ) := d (p, Analysis.clampTimeInterval hT t)
  let principal (t : ℝ) := (tangentScalarPriceCoefficients (data t)).1
  let drift (t : ℝ) := (tangentScalarPriceCoefficients (data t)).2
  have eqF : F =ᵐ[μ] fun t => Q (A t (u.val.1 t) + u.val.2 t) :=
    (periodicLpFibreDualProjection_coe T _).trans ((tangentParabolicFamily_coe d hc hT p u).fun_comp Q)
  have eqU := periodicEnergyFibreProjection_value_coe T u
  have eqW := periodicEnergyFibreProjection_derivative_coe T u
  have fixed : ∀ᵐ t ∂μ, periodicSobolevFibreProjection (U.val.1 t) = U.val.1 t := by
    filter_upwards [eqU] with t ht
    exact (congrArg (fun w : Sobolev => periodicSobolevFibreProjection w) ht).trans
      ((periodicSobolevFibreProjection_idempotent (u.val.1 t)).trans ht.symm)
  have weak : ∀ᵐ t ∂μ,
      F t (U.val.1 t) = ⟪periodicScalarPriceCurrent (principal t) (drift t) (U.val.1 t),
        (U.val.1 t).val.2.1⟫_ℝ + U.val.2 t (U.val.1 t) := by
    filter_upwards [eqF, eqU, eqW] with t hF hU hW
    let a := (p, Analysis.clampTimeInterval hT t)
    let x := U.val.1 t
    let y := u.val.1 t
    have spatial : A t = tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc a) := by
      change tangentSpatialTimePath d hc hT p t = _
      rw [tangentSpatialTimePath, Analysis.compactTimeOperatorPath_apply]
      rfl
    have form : Q (A t y) x = ⟪periodicScalarPriceCurrent (principal t) (drift t)
        (periodicSobolevFibreProjection y), x.val.2.1⟫_ℝ := by
      rw [spatial]
      exact tangentProjectedForm_eq_scalar (tangentCoefficientPath d hc a) (d a) (hx a) (hy a)
        (tangentCoefficientPath_eq_on_rectangle d hc a) (principal t) (drift t)
        (fun z hz => (tangentScalarPriceCoefficients_apply (d a) z hz.1).1)
        (fun z hz => (tangentScalarPriceCoefficients_apply (d a) z hz.1).2) y x
    have e : F t x = Q (A t y) x + Q (u.val.2 t) x := by
      change F t x = Q (A t (u.val.1 t)) x + Q (u.val.2 t) x
      calc
        _ = Q (A t y + u.val.2 t) x := congrArg (fun f : Dual => f x) hF
        _ = _ := congrArg (fun f : Dual => f x) (Q.map_add (A t y) (u.val.2 t))
    change F t x = ⟪periodicScalarPriceCurrent (principal t) (drift t) x, x.val.2.1⟫_ℝ + U.val.2 t x
    calc
      _ = Q (A t y) x + Q (u.val.2 t) x := e
      _ = _ := congrArg₂ (· + ·) (form.trans (congrArg (fun w : Sobolev =>
        ⟪periodicScalarPriceCurrent (principal t) (drift t) w, x.val.2.1⟫_ℝ) hU.symm))
        (congrArg (fun f : Dual => f x) hW.symm)
  have bounds (t : ℝ) :=
    tangentScalarPriceCoefficients_bounds (data t) (ha (Analysis.clampTimeInterval hT t))
      (hb (Analysis.clampTimeInterval hT t))
  exact norm_periodicScalarPriceMarginal_value_le hm principal drift
    (fun t _ => (bounds t).1) (fun t _ => (bounds t).2) U F fixed weak

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected equation controls the time derivative of the marginal
as well as its Bochner H¹ value. The source is projected in H⁻¹. -/
theorem norm_tangentParabolicFamily_marginal_le (hT : 0 ≤ T)
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (p : P)
    {m K : ℝ} (hm : 0 < m)
    (ha : ∀ t : ↥(Icc 0 T), ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (d (p, t)).a x / 2)
    (hb : ∀ t : ↥(Icc 0 T), ∀ x ∈ Icc (0 : ℝ) 1, |(deriv (d (p, t)).a x + (d (p, t)).a x) / 2| ≤ K)
    (u : UnitEnergyGraph T) :
    let C := Real.exp ((m + K ^ 2 / m) * T) / (m / 2)
    ‖periodicEnergyFibreProjection T u‖ ≤ max C (1 + ‖tangentSpatialTimePath d hc hT p‖ * C) *
      ‖periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)‖ := by
  intro C
  let μ : Measure ℝ := UnitTimeMeasure T
  let U := periodicEnergyFibreProjection T u
  let Q : Dual →L[ℝ] Dual := periodicSobolevFibreDualProjection
  let Q₂ : Lp Dual 2 μ →L[ℝ] Lp Dual 2 μ := periodicLpFibreDualProjection T
  let A : BoundedContinuousFunction ℝ SpatialForm := tangentSpatialTimePath d hc hT p
  let M : Lp Sobolev 2 μ →L[ℝ] Lp Dual 2 μ :=
    Analysis.lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊ (ae_of_all _ A.norm_coe_le_norm)
  let F := Q₂ (tangentParabolicFamily d hc hT p u)
  have he : F = Q₂ (tangentParabolicFamily d hc hT p U) :=
    DFunLike.congr_fun (tangentParabolicFamily_comp_fibreProjection d hc hT hx hy p) u
  have eqU : Q₂ U.val.2 = U.val.2 := by
    change Q₂ (Q₂ u.val.2) = Q₂ u.val.2
    have e₁ := periodicLpFibreDualProjection_coe T (Q₂ u.val.2)
    have e₂ := periodicLpFibreDualProjection_coe T u.val.2
    apply Lp.ext
    filter_upwards [e₁, e₂] with t h₁ h₂
    exact h₁.trans ((congrArg (fun f : Dual => Q f) h₂).trans
      ((periodicSobolevFibreDualProjection_idempotent (u.val.2 t)).trans h₂.symm))
  have hw : U.val.2 = F - Q₂ (M U.val.1) := by
    have h : F = Q₂ (M U.val.1 + U.val.2) := he
    have hsum : F = Q₂ (M U.val.1) + U.val.2 :=
      h.trans ((Q₂.map_add (M U.val.1) U.val.2).trans (congrArg (Q₂ (M U.val.1) + ·) eqU))
    exact (eq_sub_of_add_eq' hsum.symm)
  have nM : ‖M‖ ≤ ‖A‖ := by
    dsimp only [M, Analysis.lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  have hu : ‖U.val.1‖ ≤ C * ‖F‖ :=
    norm_tangentParabolicFamily_marginal_value_le d hc hT hx hy p hm ha hb u
  have hM : ‖Q₂ (M U.val.1)‖ ≤ ‖A‖ * ‖U.val.1‖ :=
    (norm_periodicLpFibreDualProjection_apply_le T (M U.val.1)).trans
      ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right nM (norm_nonneg _)))
  have hn : ‖U.val.2‖ ≤ (1 + ‖A‖ * C) * ‖F‖ := by
    calc
      ‖U.val.2‖ = ‖F - Q₂ (M U.val.1)‖ := congrArg (fun v : Lp Dual 2 μ => ‖v‖) hw
      _ ≤ ‖F‖ + ‖Q₂ (M U.val.1)‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + ‖A‖ * (C * ‖F‖) := by
        exact add_le_add_right (hM.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) _
      _ = _ := by ring
  change max ‖U.val.1‖ ‖U.val.2‖ ≤ max C (1 + ‖A‖ * C) * ‖F‖
  exact max_le
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end Parameterized

set_option maxHeartbeats 280000 in
set_option backward.isDefEq.respectTransparency false in
/-- The marginal energy estimate is uniform over a compact parameter space
when the two scalar coefficient bounds are uniform. -/
theorem exists_uniform_tangentParabolicFamily_marginal_bound {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥UnitRectangle =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) {m K : ℝ} (hm : 0 < m)
    (ha : ∀ p t x, x ∈ Icc (0 : ℝ) 1 → m ≤ (d (p, t)).a x / 2)
    (hb : ∀ p t x, x ∈ Icc (0 : ℝ) 1 → |(deriv (d (p, t)).a x + (d (p, t)).a x) / 2| ≤ K) :
    ∃ B : ℝ≥0, ∀ p (u : periodicEnergyGraph 1 1 T),
      ‖periodicEnergyFibreProjection T u‖ ≤ (B : ℝ) *
        ‖periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)‖ := by
  let A : P → BoundedContinuousFunction ℝ SpatialForm := tangentSpatialTimePath d hc hT
  let C := Real.exp ((m + K ^ 2 / m) * T) / (m / 2)
  have hC : 0 ≤ C := div_nonneg (Real.exp_nonneg _) (half_pos hm).le
  have cA : Continuous A := continuous_tangentSpatialTimePath d hc hT
  let n (p : P) : ℝ := ‖A p‖
  have cn : Continuous n := cA.norm
  have scomp : IsCompact (range n) := isCompact_range (f := n) cn
  have bounded : BddAbove (range n) := IsCompact.bddAbove (α := ℝ) scomp
  obtain ⟨N, hN⟩ := bounded
  refine ⟨⟨max C (1 + N * C), hC.trans (le_max_left _ _)⟩, fun p u => ?_⟩
  let F := periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)
  change ‖periodicEnergyFibreProjection T u‖ ≤ max C (1 + N * C) * ‖F‖
  have estimate : ‖periodicEnergyFibreProjection T u‖ ≤ max C (1 + ‖A p‖ * C) * ‖F‖ :=
    norm_tangentParabolicFamily_marginal_le d hc hT hx hy p hm (ha p) (hb p) u
  have size : 1 + ‖A p‖ * C ≤ 1 + N * C :=
    add_le_add_right (mul_le_mul_of_nonneg_right (show n p ≤ N from hN ⟨p, rfl⟩) hC) 1
  exact estimate.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl size) (norm_nonneg F))

/-- Time paths taking the same reference values give the same physical
parabolic operator, even if they belong to different families. -/
theorem tangentParabolicFamily_eq_of_slice {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {T : ℝ} (hT : 0 ≤ T) (d : P × ↥(Icc 0 T) → TorusLSVData) (d' : Q × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥UnitRectangle =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (hc' : Continuous (fun w : (Q × ↥(Icc 0 T)) × ↥UnitRectangle =>
      tangentCurrentCoefficientVector (d' w.1) w.2.val))
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (hx' : ∀ a, (d' a).Lx = 1) (hy' : ∀ a, (d' a).Ly = 1)
    (p : P) (q : Q) (h : ∀ s, d (p,s) = d' (q,s)) :
    tangentParabolicFamily d hc hT p = tangentParabolicFamily d' hc' hT q := by
  have forms : tangentSpatialTimePath d hc hT p = tangentSpatialTimePath d' hc' hT q := by
    apply BoundedContinuousFunction.ext
    intro t
    apply spatialForm_eq_of_eq_smooth
    intro u v su sv pu pv
    have e := tangentSpatialTimePath_on_smooth_clamped d hc hT hx hy p t u v su sv pu pv
    have e' := tangentSpatialTimePath_on_smooth_clamped d' hc' hT hx' hy' q t u v su sv pu pv
    dsimp only at e e'
    rw [h (Analysis.clampTimeInterval hT t)] at e
    exact e.trans e'.symm
  exact congrArg (unitTimeEnergyOperator (T := T)) forms

private abbrev InterpolationParameter := ↥(Icc (0 : ℝ) 1)

private def interpolatedCylinder {T : ℝ} (d : ↥(Icc 0 T) → TorusLSVData)
    (w : InterpolationParameter × ↥(Icc 0 T)) : TorusLSVData :=
  interpolateTangentReference w.1 (d w.2)

private theorem continuous_interpolatedCylinderCoefficients {T : ℝ}
    (d : ↥(Icc 0 T) → TorusLSVData) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    Continuous (fun w : (InterpolationParameter × ↥(Icc 0 T)) × ↥UnitRectangle =>
      tangentCurrentCoefficientVector (interpolatedCylinder d w.1) w.2.val) :=
  (continuous_tangentCurrentCoefficientVector (interpolatedCylinder d) 1 (fun w => hy w.2)
    hd.interpolate).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The parabolic operators along the primitive interpolation of the recalibration
reference on the unit torus. The coefficient integrals are recomputed
after interpolation, before the operators are assembled. -/
def interpolatedTangentParabolicFamily {T : ℝ} (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData)
    (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d) (θ : InterpolationParameter) :
    UnitEnergyGraph T →L[ℝ] Lp Dual 2 (UnitTimeMeasure T) :=
  tangentParabolicFamily (interpolatedCylinder d) (continuous_interpolatedCylinderCoefficients d hy hd) hT θ

/-- The primitive interpolation gives an operator-norm continuous path on
the entire zero-trace time-energy graph. -/
theorem continuous_interpolatedTangentParabolicFamily {T : ℝ} (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData)
    (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    Continuous (interpolatedTangentParabolicFamily hT d hy hd) :=
  continuous_tangentParabolicFamily (interpolatedCylinder d) (continuous_interpolatedCylinderCoefficients d hy hd) hT

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- The weak physical endpoints agree when their two currents agree on
the smooth core at every time. -/
theorem interpolatedTangentParabolicFamily_one_eq_of_currents {T : ℝ} (hT : 0 ≤ T)
    (d e : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (ex : ∀ t, (e t).Lx = 1) (ey : ∀ t, (e t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) (he : TangentPrimitiveContinuity e)
    (hp : ∀ t (u : smoothPeriodicFunctions 1 1), tangentPriceCurrent (d t) u.val = tangentPriceCurrent (e t) u.val)
    (hf : ∀ t (u : smoothPeriodicFunctions 1 1), tangentFactorCurrent (d t) u.val = tangentFactorCurrent (e t) u.val) :
    interpolatedTangentParabolicFamily hT d hy hd ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      interpolatedTangentParabolicFamily hT e ey he ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  let endpoint : InterpolationParameter := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let D := interpolatedCylinder d
  let E := interpolatedCylinder e
  let cd := continuous_interpolatedCylinderCoefficients d hy hd
  let ce := continuous_interpolatedCylinderCoefficients e ey he
  let A := tangentSpatialTimePath D cd hT endpoint
  let B := tangentSpatialTimePath E ce hT endpoint
  have forms : A = B := by
    apply BoundedContinuousFunction.ext
    intro t
    let τ := Analysis.clampTimeInterval hT t
    apply spatialForm_eq_of_eq_smooth
    intro u v su sv pu pv
    let U : smoothPeriodicFunctions 1 1 := ⟨u,su,pu⟩
    have d_eq : D (endpoint,τ) = d τ := interpolateTangentReference_one (d τ)
    have e_eq : E (endpoint,τ) = e τ := interpolateTangentReference_one (e τ)
    have p_eq : tangentPriceCurrent (d τ) u = tangentPriceCurrent (e τ) u := hp τ U
    have f_eq : tangentFactorCurrent (d τ) u = tangentFactorCurrent (e τ) u := hf τ U
    have da := tangentSpatialTimePath_on_smooth_clamped D cd hT (fun p => hx p.2)
      (fun p => hy p.2) endpoint t u v su sv pu pv
    have eb := tangentSpatialTimePath_on_smooth_clamped E ce hT (fun p => ex p.2)
      (fun p => ey p.2) endpoint t u v su sv pu pv
    change A t _ _ = -(∫ z, v z * (partialX (tangentPriceCurrent (D (endpoint,τ)) u) z +
      partialY (tangentFactorCurrent (D (endpoint,τ)) u) z) ∂rectangleMeasure 1 1) at da
    change B t _ _ = -(∫ z, v z * (partialX (tangentPriceCurrent (E (endpoint,τ)) u) z +
      partialY (tangentFactorCurrent (E (endpoint,τ)) u) z) ∂rectangleMeasure 1 1) at eb
    rw [d_eq, p_eq, f_eq] at da
    rw [e_eq] at eb
    exact da.trans eb.symm
  exact congrArg (unitTimeEnergyOperator (T := T)) forms

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The estimate for the marginal is uniform along the physical
interpolation. The scalar constants use the reference bounds and those
of the constant-coefficient endpoint. -/
theorem exists_uniform_interpolatedTangent_marginal_bound {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) {m K : ℝ} (hm : 0 < m)
    (ha : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (d t).a x / 2)
    (hb : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, |(deriv (d t).a x + (d t).a x) / 2| ≤ K) :
    ∃ B : ℝ≥0, ∀ θ (u : UnitEnergyGraph T),
      ‖periodicEnergyFibreProjection T u‖ ≤ (B : ℝ) *
        ‖periodicLpFibreDualProjection T (interpolatedTangentParabolicFamily hT d hy hd θ u)‖ := by
  let m₁ := min (1 / 2 : ℝ) m
  let K₁ := max (1 / 2 : ℝ) K
  let c := continuous_interpolatedCylinderCoefficients d hy hd
  have hm₁ : 0 < m₁ := lt_min (by norm_num) hm
  let _ : CompactSpace InterpolationParameter := isCompact_iff_compactSpace.mp isCompact_Icc
  have hma (θ : InterpolationParameter) (t : ↥(Icc 0 T)) (x : ℝ) (hx₁ : x ∈ Icc (0 : ℝ) 1) :
      m₁ ≤ (interpolatedCylinder d (θ, t)).a x / 2 := by
    have h₀ := mul_le_mul_of_nonneg_left (min_le_left (1 / 2 : ℝ) m)
      (sub_nonneg.mpr θ.prop.2)
    have h₁ := mul_le_mul_of_nonneg_left ((min_le_right (1 / 2 : ℝ) m).trans (ha t x hx₁)) θ.prop.1
    change m₁ ≤ ((1 - (θ : ℝ)) + (θ : ℝ) * (d t).a x) / 2
    linarith only [h₀, h₁]
  have hmb (θ : InterpolationParameter) (t : ↥(Icc 0 T)) (x : ℝ) (hx₁ : x ∈ Icc (0 : ℝ) 1) :
      |(deriv (interpolatedCylinder d (θ, t)).a x + (interpolatedCylinder d (θ, t)).a x) / 2| ≤ K₁ := by
    have ed : deriv (interpolatedCylinder d (θ,t)).a x = (θ : ℝ) * deriv (d t).a x :=
      ((((d t).sa.differentiable (by simp) x).hasDerivAt.const_mul (θ : ℝ)).const_add (1 - (θ : ℝ))).deriv
    rw [ed]
    change |((θ : ℝ) * deriv (d t).a x + ((1 - (θ : ℝ)) + (θ : ℝ) * (d t).a x)) / 2| ≤ K₁
    rw [show ((θ : ℝ) * deriv (d t).a x + ((1 - (θ : ℝ)) + (θ : ℝ) * (d t).a x)) / 2 =
      (1 - (θ : ℝ)) * (1 / 2) + (θ : ℝ) * ((deriv (d t).a x + (d t).a x) / 2) by ring]
    calc
      _ ≤ |(1 - (θ : ℝ)) * (1 / 2)| + |(θ : ℝ) * ((deriv (d t).a x + (d t).a x) / 2)| :=
        abs_add_le _ _
      _ ≤ (1 - (θ : ℝ)) * K₁ + (θ : ℝ) * K₁ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr θ.prop.2), abs_of_nonneg θ.prop.1,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr θ.prop.2))
          (mul_le_mul_of_nonneg_left ((hb t x hx₁).trans (le_max_right _ _)) θ.prop.1)
      _ = K₁ := by ring
  exact exists_uniform_tangentParabolicFamily_marginal_bound hT (interpolatedCylinder d) c
    (fun p => hx p.2) (fun p => hy p.2) hm₁ (fun θ t x h => hma θ t x h) (fun θ t x h => hmb θ t x h)

/-- The initial endpoint of the interpolation is the exact invertible
constant-coefficient anchor. -/
theorem interpolatedTangentParabolicFamily_zero {T : ℝ} (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    interpolatedTangentParabolicFamily hT d hy hd ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      periodicEnergyOperator tangentContinuationAnchorForm :=
  tangentParabolicFamily_anchor (interpolatedCylinder d) (continuous_interpolatedCylinderCoefficients d hy hd) hT
    (fun w => hx w.2) (fun w => hy w.2) (fun t => interpolateTangentReference_zero (d t) (hx t) (hy t))

/-- The terminal spatial form realizes the unmodified reference on the
smooth core at every time on the closed interval. -/
theorem interpolatedTangentSpatialTimePath_one_on_smooth {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) (t : ↥(Icc 0 T))
    (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    tangentSpatialTimePath (interpolatedCylinder d) (continuous_interpolatedCylinderCoefficients d hy hd)
      hT ⟨1, right_mem_Icc.mpr zero_le_one⟩ t (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent (d t) u) z + partialY (tangentFactorCurrent (d t) u) z)
        ∂rectangleMeasure 1 1) := by
  simpa only [interpolatedCylinder, interpolateTangentReference_one] using
    tangentSpatialTimePath_on_smooth (interpolatedCylinder d) (continuous_interpolatedCylinderCoefficients d hy hd) hT
      (fun w => hx w.2) (fun w => hy w.2) ⟨1, right_mem_Icc.mpr zero_le_one⟩ t t.prop u v su sv pu pv

/-- Energy-order continuation for the interpolated reference. The remaining
estimate is one uniform lower bound on the same zero-trace graph. -/
theorem interpolatedTangentParabolicFamily_isInvertible_of_uniform_bound {T : ℝ}
    (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) (C : ℝ≥0)
    (hbound : ∀ θ (u : UnitEnergyGraph T), ‖u‖ ≤ (C : ℝ) * ‖interpolatedTangentParabolicFamily hT d hy hd θ u‖)
    (θ : InterpolationParameter) : (interpolatedTangentParabolicFamily hT d hy hd θ).IsInvertible := by
  let _ : PreconnectedSpace InterpolationParameter := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hstart (t : ↥(Icc 0 T)) : interpolatedCylinder d (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
      tangentContinuationAnchorData := interpolateTangentReference_zero (d t) (hx t) (hy t)
  exact tangentParabolicFamily_isInvertible_of_uniform_bound (interpolatedCylinder d)
    (continuous_interpolatedCylinderCoefficients d hy hd) hT (fun w => hx w.2) (fun w => hy w.2) hstart C hbound θ

set_option maxHeartbeats 1500000 in
/-- The physical primitive interpolation preserves the zero-marginal
subspace at every parameter on the full time-energy graph. -/
theorem interpolatedTangentParabolicFamily_preserves_zero_fibre {T : ℝ}
    (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) (θ : InterpolationParameter) (u : UnitEnergyGraph T)
    (hu : periodicSobolevFibreProjection.compLpL 2 (UnitTimeMeasure T) u.val.1 = 0) :
    periodicLpFibreDualProjection T (interpolatedTangentParabolicFamily hT d hy hd θ u) = 0 := by
  have h := tangentParabolicFamily_comp_fibreProjection (interpolatedCylinder d)
    (continuous_interpolatedCylinderCoefficients d hy hd) hT (fun w => hx w.2) (fun w => hy w.2) θ
  let B := interpolatedTangentParabolicFamily hT d hy hd θ
  let Q := periodicLpFibreDualProjection T
  have he : Q (B u) = Q (B (periodicEnergyFibreProjection T u)) := DFunLike.congr_fun h u
  have hz : periodicEnergyFibreProjection T u = 0 := (periodicEnergyFibreProjection_eq_zero_iff_value hT u).mpr hu
  have hb : B (periodicEnergyFibreProjection T u) = 0 := (congrArg (fun w : UnitEnergyGraph T => B w) hz).trans B.map_zero
  exact he.trans ((congrArg (fun f : Lp Dual 2 (UnitTimeMeasure T) => Q f) hb).trans Q.map_zero)

end
end DufetelleMath.MathematicalFinance
