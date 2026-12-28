/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Foundations.MeasureTheory.CenteredDensityEnergy

/-! Conjugation from the moving gamma pivot to a fixed reference pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The multiplier that transfers the moving squared-energy weight to
the fixed gamma pivot. -/
noncomputable def cirMovingPivotMultiplier (initial speed t y : ℝ) : ℝ :=
  Real.exp ((initial-speed*t)*y/2)

theorem cirMovingPivotMultiplier_pos (a L t y : ℝ) :
    0 < cirMovingPivotMultiplier a L t y := Real.exp_pos _

/-- The conjugation transfers the time derivative into a derivative on
the fixed pivot and the positive mass term in the equation. -/
theorem hasDerivAt_cirMovingPivot_time
    (a L y t : ℝ) {u : ℝ → ℝ} {ut : ℝ} (hu : HasDerivAt u ut t) :
    HasDerivAt (fun s => cirMovingPivotMultiplier a L s y * u s)
      (cirMovingPivotMultiplier a L t y * ut -
        (L/2)*y*(cirMovingPivotMultiplier a L t y*u t)) t := by
  have hA : HasDerivAt (fun s : ℝ => (a-L*s)*y/2) ((-L)*y/2) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul L).const_sub a).mul_const y
      |>.div_const 2
  exact (hA.exp.fun_mul hu).congr_deriv (by dsimp [cirMovingPivotMultiplier]; ring)

/-- The price derivative commutes with the conjugation, which depends
on time and factor only. -/
theorem hasDerivAt_cirMovingPivot_price
    (a L t y x : ℝ) {u : ℝ → ℝ} {ux : ℝ} (hu : HasDerivAt u ux x) :
    HasDerivAt (fun z => cirMovingPivotMultiplier a L t y * u z)
      (cirMovingPivotMultiplier a L t y * ux) x :=
  hu.const_mul (cirMovingPivotMultiplier a L t y)

/-- Conjugating the vertical derivative introduces one half of the current tilt. -/
theorem hasDerivAt_cirMovingPivot_factor
    (a L t y : ℝ) {u : ℝ → ℝ} {uy : ℝ} (hu : HasDerivAt u uy y) :
    HasDerivAt (fun z => cirMovingPivotMultiplier a L t z * u z)
      (cirMovingPivotMultiplier a L t y * uy +
        (a-L*t)/2*(cirMovingPivotMultiplier a L t y*u y)) y := by
  have hA : HasDerivAt (fun z : ℝ => (a-L*t)*z/2) ((a-L*t)/2) y := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul (a-L*t)).div_const 2
  exact (hA.exp.fun_mul hu).congr_deriv (by dsimp [cirMovingPivotMultiplier]; ring)

/-- The squared norm in the fixed pivot is exactly the squared norm
under the exponentially tilted reference weight. -/
theorem sq_cirMovingPivotMultiplier_mul (a L t y u : ℝ) :
    (cirMovingPivotMultiplier a L t y*u)^2 = Real.exp ((a-L*t)*y) * u^2 := by
  rw [mul_pow, pow_two (cirMovingPivotMultiplier a L t y), cirMovingPivotMultiplier, ← Real.exp_add]
  congr 2
  ring

/-- Conjugation commutes with multiplication by a mark and with the
positive part used to test the equation. -/
theorem cirMovingPivot_commutes_mark_and_positivePart (a L t y u mark : ℝ) :
    cirMovingPivotMultiplier a L t y * (mark*u) =
      mark * (cirMovingPivotMultiplier a L t y*u) ∧
    cirMovingPivotMultiplier a L t y * max u 0 =
      max (cirMovingPivotMultiplier a L t y*u) 0 := by
  refine ⟨by ring, ?_⟩
  rw [mul_max_of_nonneg _ _ (cirMovingPivotMultiplier_pos _ _ _ _).le, mul_zero]

/-- The gamma divergence transforms into the original divergence of the
conjugated flux and a zero-order correction. -/
theorem cirMovingPivot_conjugate_factor_flux
    {ν rate a L t y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 < y)
    {G : ℝ → ℝ} {Gy : ℝ} (hG : HasDerivAt G Gy y) :
    let density := gammaPDFReal ν rate
    cirMovingPivotMultiplier a L t y *
      (deriv (fun z => density z * G z) y / density y) =
      deriv (fun z => density z * (cirMovingPivotMultiplier a L t z * G z)) y / density y -
        (a-L*t)/2*(cirMovingPivotMultiplier a L t y*G y) := by
  intro density
  have hd := DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior ν rate y hy
  have hOld : HasDerivAt (fun z => density z * G z)
      ((((ν-1)/y-rate)*density y)*G y + density y*Gy) y := hd.fun_mul hG
  have hNew := hd.fun_mul (hasDerivAt_cirMovingPivot_factor a L t y hG)
  have hpos : 0 < density y := by
    dsimp [density]
    rw [gammaPDFReal, ite_eq_left hy.le]
    positivity
  rw [hOld.deriv]
  change _ = deriv (fun z => gammaPDFReal ν rate z * (cirMovingPivotMultiplier a L t z * G z)) y /
    density y - _
  rw [hNew.deriv]
  field_simp [hpos.ne']
  ring

/-- Conjugation also commutes with the negative part used for positivity. -/
theorem cirMovingPivot_commutes_negativePart (a L t y u : ℝ) :
    cirMovingPivotMultiplier a L t y * max (-u) 0 =
      max (-(cirMovingPivotMultiplier a L t y*u)) 0 := by
  simpa only [mul_neg] using (cirMovingPivot_commutes_mark_and_positivePart a L t y (-u) 1).2

/-- The exact conjugated normalized equation at a physical point. The
price current commutes with the multiplier, and the factor current acquires
its zero-order correction in the fixed pivot. -/
theorem cirMovingPivot_conjugate_normalized_equation
    {ν rate a L t x y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 < y)
    (Q F G : ℝ → ℝ) {u : ℝ → ℝ} {ut Gy q rhs : ℝ}
    (hu : HasDerivAt u ut t) (hF : DifferentiableAt ℝ (fun z => Q z * F z) x)
    (hG : HasDerivAt G Gy y)
    (hBalance : ut + q*u t = deriv (fun z => Q z*F z) x / Q x +
      deriv (fun z => gammaPDFReal ν rate z*G z) y / gammaPDFReal ν rate y + rhs) :
    let v (s : ℝ) := cirMovingPivotMultiplier a L s y*u s
    let M := cirMovingPivotMultiplier a L t y
    deriv v t + (L/2)*y*v t + q*v t =
      deriv (fun z => Q z*(M*F z)) x / Q x +
        deriv (fun z => gammaPDFReal ν rate z*(cirMovingPivotMultiplier a L t z*G z)) y /
          gammaPDFReal ν rate y - (a-L*t)/2*(M*G y) + M*rhs := by
  intro v M
  have hTime := (hasDerivAt_cirMovingPivot_time a L y t hu).deriv
  have hPrice : deriv (fun z => Q z*(M*F z)) x = M*deriv (fun z => Q z*F z) x := by
    have hEq : (fun z => Q z*(M*F z)) = fun z => M*(Q z*F z) := by
      funext z
      ring
    rw [hEq, (hF.hasDerivAt.const_mul M).deriv]
  have hFactor := cirMovingPivot_conjugate_factor_flux (a := a) (L := L) (t := t) hν hr hy hG
  change M * (deriv (fun z => gammaPDFReal ν rate z*G z) y / gammaPDFReal ν rate y) = _ at hFactor
  rw [show deriv v t = _ from hTime, hPrice]
  change M*ut-(L/2)*y*(M*u t)+(L/2)*y*(M*u t)+q*(M*u t) =
    M*deriv (fun z => Q z*F z) x / Q x + _ - _ + _
  calc
    _ = M*(ut+q*u t) := by ring
    _ = _ := by rw [hBalance, mul_add, mul_add, hFactor]; ring

/-- Original centering transfers to the fixed pivot with an inverse
multiplier in the test function. -/
theorem integral_cirMovingPivot_referenceMean (a L t : ℝ) (μ : Measure ℝ) (u : ℝ → ℝ) :
    (∫ y, Real.exp (-((a-L*t)*y/2))*(cirMovingPivotMultiplier a L t y*u y) ∂μ) =
      ∫ y, u y ∂μ := by
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  change Real.exp (-((a-L*t)*y/2))*(Real.exp ((a-L*t)*y/2)*u y) = u y
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- On the smooth interior core, conjugation changes the vertical
gradient by a factor-mass term. The two estimates are uniform once
the moving tilt has a common bound. -/
theorem cirMovingPivot_vertical_energy_bounds
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool)
    (a L t : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (huS : HasCompactSupport u) (hupos : tsupport u ⊆ Ioi 0) :
    let W (y : ℝ) := (if heavy then 1+y else 1) * gammaPDFReal ν rate y
    let v (y : ℝ) := cirMovingPivotMultiplier a L t y*u y
    let Efix := ∫ y, y*W y*(deriv v y)^2
    let Emove := ∫ y, y*W y*(Real.exp ((a-L*t)*y)*(deriv u y)^2)
    let mass := ∫ y, y*W y*(v y)^2
    Efix ≤ 2*Emove + (a-L*t)^2/2*mass ∧
      Emove ≤ 2*Efix + (a-L*t)^2/2*mass := by
  intro W v Efix Emove mass
  let P (y : ℝ) := cirMovingPivotMultiplier a L t y
  let G (y : ℝ) := y*W y
  let q := (a-L*t)/2
  have hP : ContDiff ℝ ∞ P := by
    unfold P cirMovingPivotMultiplier
    fun_prop
  have hv : ContDiff ℝ ∞ v := hP.mul hu
  have hS : HasCompactSupport v := huS.mul_left
  have hSub : tsupport v ⊆ tsupport u := by
    apply closure_mono
    intro y hy
    apply Function.mem_support.mpr
    intro hzero
    exact Function.mem_support.mp hy (by simp [v, hzero])
  have hW : ContinuousOn W (Ioi 0) := by
    have hσ : Continuous (fun y : ℝ => if heavy then 1+y else 1) := by cases heavy <;> simp <;> fun_prop
    exact hσ.continuousOn.mul (fun y hy => (DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior
      ν rate y hy).continuousAt.continuousWithinAt)
  have hG : ContinuousOn G (Ioi 0) := continuousOn_id.mul hW
  have hG₀ (y : ℝ) : 0 ≤ G y := by
    by_cases hy : 0 ≤ y
    · have hσ : 0 ≤ (if heavy then 1+y else 1) := by
        cases heavy
        · exact zero_le_one
        · change 0 ≤ 1+y; linarith
      exact mul_nonneg hy (mul_nonneg hσ (gammaPDFReal_nonneg hν hr y))
    · simp [G, W, gammaPDFReal, hy]
  have hInt (w : ℝ → ℝ) (hw : Continuous w) (hSupport : HasCompactSupport w)
      (hpos : tsupport w ⊆ Ioi 0) : Integrable (fun y => G y*(w y)^2) := by
    have h : IntegrableOn (fun y => G y*(w y)^2) (tsupport w) :=
      ((hG.mul (hw.pow 2).continuousOn).mono hpos).integrableOn_compact hSupport
    refine h.integrable_of_forall_notMem_eq_zero (fun y hy => ?_)
    rw [image_eq_zero_of_notMem_tsupport hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
  let Du (y : ℝ) := P y * deriv u y
  have hDuC : Continuous Du := hP.continuous.mul (hu.continuous_deriv (by simp))
  have hDuS : HasCompactSupport Du := huS.deriv.mul_left
  have hDus : tsupport Du ⊆ Ioi 0 := by
    apply Subset.trans _ hupos
    apply closure_minimal _ (isClosed_tsupport u)
    intro y hy
    by_contra hn
    exact Function.mem_support.mp hy (by simp [Du, deriv_of_notMem_tsupport hn])
  have hVd : ∀ y, deriv v y = Du y + q * v y := by
    intro y
    exact (hasDerivAt_cirMovingPivot_factor a L t y
      ((hu.differentiable (by simp) y).hasDerivAt)).deriv
  have hVpos : tsupport (deriv v) ⊆ Ioi 0 := tsupport_deriv_subset.trans (hSub.trans hupos)
  have iFix := hInt (deriv v) (hv.continuous_deriv (by simp)) hS.deriv hVpos
  have iMove := hInt Du hDuC hDuS hDus
  have iMass := hInt v hv.continuous hS (hSub.trans hupos)
  have hMoveEq : (∫ y, G y*(Du y)^2) = Emove := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun y => ?_)
    dsimp only [Du, P, Emove, G]
    rw [sq_cirMovingPivotMultiplier_mul]
  have cmp (A B' : ℝ → ℝ)
      (hIB : Integrable (fun y => G y*(B' y)^2))
      (hPoint : ∀ y, (A y)^2 ≤ 2*(B' y)^2 + 2*q^2*(v y)^2) :
      (∫ y, G y*(A y)^2) ≤ 2*(∫ y, G y*(B' y)^2) + 2*q^2*mass := by
    have hi := (hIB.const_mul 2).add (iMass.const_mul (2*q^2))
    have hg : (∫ y, G y*(A y)^2) ≤ ∫ y, 2*(G y*(B' y)^2)+2*q^2*(G y*(v y)^2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun y => mul_nonneg (hG₀ y) (sq_nonneg _)))
        hi (Eventually.of_forall (fun y => ?_))
      exact (mul_le_mul_of_nonneg_left (hPoint y) (hG₀ y)).trans_eq (by ring)
    have he := integral_add (hIB.const_mul (2 : ℝ)) (iMass.const_mul (2*q^2))
    simp only [integral_const_mul] at he
    exact hg.trans_eq he
  have hcoef : 2*q^2 = (a-L*t)^2/2 := by dsimp only [q]; ring
  constructor
  · have hw := cmp (deriv v) Du iMove (fun y => by rw [hVd]; nlinarith only [sq_nonneg (Du y-q*v y)])
    rwa [hMoveEq, hcoef] at hw
  · have hw := cmp Du (deriv v) iFix (fun y => by rw [hVd]; nlinarith only [sq_nonneg (Du y+2*q*v y)])
    rwa [hMoveEq, hcoef] at hw

/-- The factor-mass term is a bounded bilinear form on each fixed
CIR energy pivot. The exact gamma Hardy constants control the bound. -/
theorem cirFactorPotential_pairing_sq_le
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : HasCompactSupport f) (hgS : HasCompactSupport g)
    (hfpos : tsupport f ⊆ Ioi 0) (hgpos : tsupport g ⊆ Ioi 0) :
    let W (y : ℝ) := (if heavy then 1+y else 1) * gammaPDFReal ν rate y
    let C := 2*(ν + if heavy then 1 else 0)/rate
    let B := 4/rate^2
    let budget (u : ℝ → ℝ) :=
      C*(∫ y, (u y)^2 * W y) + B*(∫ y, y*(deriv u y)^2 * W y)
    Integrable (fun y => y*W y*f y*g y) ∧ (∫ y, y*W y*f y*g y)^2 ≤ budget f * budget g := by
  intro W C B budget
  let V (y : ℝ) := y * W y
  have hν₀ : 0 < ν := by linarith
  have hW : Measurable W := by
    have hσ : Measurable (fun y : ℝ => if heavy then 1+y else 1) := by
      cases heavy
      · exact measurable_const
      · exact measurable_const.add measurable_id
    exact hσ.mul (measurable_gammaPDFReal ν rate)
  have hV (y : ℝ) : 0 ≤ V y := by
    by_cases hy : 0 ≤ y
    · have hσ₀ : 0 ≤ (if heavy then 1+y else 1) := by
        cases heavy
        · exact zero_le_one
        · change 0 ≤ 1+y; linarith
      exact mul_nonneg hy (mul_nonneg hσ₀ (gammaPDFReal_nonneg hν₀ hr y))
    · simp [V, W, gammaPDFReal, hy]
  have hWC : ContinuousOn W (Ioi 0) := by
    have hσ : Continuous (fun y : ℝ => if heavy then 1+y else 1) := by
      cases heavy
      · exact continuous_const
      · exact continuous_const.add continuous_id
    exact hσ.continuousOn.mul (fun y hy => (DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior
      ν rate y hy).continuousAt.continuousWithinAt)
  have hVC : ContinuousOn V (Ioi 0) := continuousOn_id.mul hWC
  have hInt (u : ℝ → ℝ) (hu : Continuous u) (hS : HasCompactSupport u) (hpos : tsupport u ⊆ Ioi 0) :
      Integrable (fun y => V y*(u y)^2) := by
    have hI : IntegrableOn (fun y => V y*(u y)^2) (tsupport u) :=
      ((hVC.mul (hu.pow 2).continuousOn).mono hpos).integrableOn_compact hS
    refine hI.integrable_of_forall_notMem_eq_zero (fun y hy => ?_)
    rw [image_eq_zero_of_notMem_tsupport hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hBound (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hS : HasCompactSupport u) (hpos : tsupport u ⊆ Ioi 0) :
      (∫ y, V y*(u y)^2) ≤ budget u := by
    have hEq : (fun y => V y*(u y)^2) = fun y => y*(u y)^2*W y := by
      funext y; dsimp only [V]; ring
    rw [hEq]
    cases heavy
    · simpa only [W, C, B, budget, Bool.false_eq_true, ite_false, one_mul, add_zero] using
        (DufetelleMath.Probability.gammaPDFReal_hardy_interior_core hν hr u hu hS hpos).1
    · simpa only [W, C, B, budget, ite_true] using
        (DufetelleMath.Probability.gammaPDFReal_one_add_factor_hardy_interior_core hν hr u hu hS hpos).1
  obtain ⟨hI, hPair⟩ := DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le volume
    V f g (measurable_id.mul hW).aestronglyMeasurable hf.continuous.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable (Eventually.of_forall hV)
    (hInt f hf.continuous hfS hfpos) (hInt g hg.continuous hgS hgpos)
  have h₀ (u : ℝ → ℝ) : 0 ≤ ∫ y, V y*(u y)^2 :=
    integral_nonneg (fun y => mul_nonneg (hV y) (sq_nonneg _))
  refine ⟨hI, hPair.trans ?_⟩
  exact mul_le_mul (hBound f hf hfS hfpos) (hBound g hg hgS hgpos)
    (h₀ g) ((h₀ f).trans (hBound f hf hfS hfpos))

end DufetelleMath.MathematicalFinance
