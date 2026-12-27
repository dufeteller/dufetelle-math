/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.InverseMomentsStretchedLaplace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Explicit affine Riccati coefficient for the Laplace transform of
integrated CIR variance. -/

open Real MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The positive rate in the CIR affine Riccati solution. -/
noncomputable def cirIntegratedRiccatiRate (κ ξ s : ℝ) : ℝ :=
  Real.sqrt (κ^2+2*ξ^2*s)

/-- The affine Laplace coefficient of the integrated CIR factor. -/
noncomputable def cirIntegratedRiccati (κ ξ s r : ℝ) : ℝ :=
  let γ := cirIntegratedRiccatiRate κ ξ s
  2*s*(1-Real.exp (-γ*r))/((κ+γ)+(γ-κ)*Real.exp (-γ*r))

private theorem cirIntegratedRiccatiRate_ge {κ ξ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    κ ≤ cirIntegratedRiccatiRate κ ξ s := by
  calc
    κ = Real.sqrt (κ^2) := (Real.sqrt_sq hκ).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- The denominator of the explicit CIR coefficient stays positive
on the entire time line when the Laplace parameter is nonnegative. -/
theorem cirIntegratedRiccati_den_pos {κ ξ s r : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) :
    let γ := cirIntegratedRiccatiRate κ ξ s
    0 < (κ+γ)+(γ-κ)*Real.exp (-γ*r) := by
  let γ := cirIntegratedRiccatiRate κ ξ s
  have h := cirIntegratedRiccatiRate_ge (ξ := ξ) hκ.le hs
  have hγ : 0 < γ := hκ.trans_le h
  exact add_pos_of_pos_of_nonneg (add_pos hκ hγ)
    (mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le)

@[simp] theorem cirIntegratedRiccati_at_zero (κ ξ s : ℝ) :
    cirIntegratedRiccati κ ξ s 0 = 0 := by
  simp [cirIntegratedRiccati]

/-- At nonnegative times, the affine coefficient is nonnegative. -/
theorem cirIntegratedRiccati_nonneg {κ ξ s r : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    0 ≤ cirIntegratedRiccati κ ξ s r := by
  let γ := cirIntegratedRiccatiRate κ ξ s
  have hγ := hκ.le.trans (cirIntegratedRiccatiRate_ge (ξ := ξ) hκ.le hs)
  have he : Real.exp (-γ*r) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hγ) hr)
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) (sub_nonneg.mpr he))
    (cirIntegratedRiccati_den_pos (ξ := ξ) (r := r) hκ hs).le

/-- The stated exponential fraction solves the CIR integrated-variance
Riccati equation, including at the initial time. -/
theorem hasDerivAt_cirIntegratedRiccati {κ ξ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (r : ℝ) :
    HasDerivAt (cirIntegratedRiccati κ ξ s)
      (s-κ*cirIntegratedRiccati κ ξ s r-ξ^2/2*(cirIntegratedRiccati κ ξ s r)^2) r := by
  let γ := cirIntegratedRiccatiRate κ ξ s
  let E := fun t => Real.exp (-γ*t)
  let N := fun t => 2*s*(1-E t)
  let D := fun t => (κ+γ)+(γ-κ)*E t
  have hD : 0 < D r := cirIntegratedRiccati_den_pos hκ hs
  have hE : HasDerivAt E (E r*(-γ)) r := by
    simpa only [E,id_eq,mul_one] using ((hasDerivAt_id r).const_mul (-γ)).exp
  have hN : HasDerivAt N (2*s*(-(E r*(-γ)))) r := (hE.const_sub 1).const_mul (2*s)
  have hDen : HasDerivAt D ((γ-κ)*(E r*(-γ))) r := (hE.const_mul (γ-κ)).const_add (κ+γ)
  have hQ := hN.div hDen hD.ne'
  change HasDerivAt (cirIntegratedRiccati κ ξ s) _ r at hQ
  convert hQ using 1
  have hγ : γ^2 = κ^2+2*ξ^2*s := Real.sq_sqrt (by positivity)
  change s-κ*(N r/D r)-ξ^2/2*(N r/D r)^2 =
    (2*s*(-(E r*(-γ)))*D r-N r*((γ-κ)*(E r*(-γ))))/(D r)^2
  field_simp [hD.ne']
  dsimp only [N,D]
  linear_combination (2*s*(1-E r)^2)*hγ

/-- A direct lower bound for large Laplace parameters on any time slice
whose distance from the initial time controls the exponential. -/
theorem cirIntegratedRiccati_sqrt_lower {κ ξ s r : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ) (hs : 0 < s)
    (hLarge : κ^2 ≤ 2*ξ^2*s) (hTime : 2 ≤ cirIntegratedRiccatiRate κ ξ s*r) :
    Real.sqrt s/(4*ξ) ≤ cirIntegratedRiccati κ ξ s r := by
  let γ := cirIntegratedRiccatiRate κ ξ s
  let E := Real.exp (-γ*r)
  let D := (κ+γ)+(γ-κ)*E
  have hγ₀ : 0 < γ := hκ.trans_le (cirIntegratedRiccatiRate_ge hκ.le hs.le)
  have hκγ : κ ≤ γ := cirIntegratedRiccatiRate_ge hκ.le hs.le
  have hγ : γ^2 = κ^2+2*ξ^2*s := Real.sq_sqrt (by positivity)
  have hE₀ : 0 < E := Real.exp_pos _
  have hE : E ≤ 1/2 := by
    have hexp : 2 ≤ Real.exp (γ*r) := by
      linarith only [hTime, Real.add_one_le_exp (γ*r)]
    dsimp only [E]
    rw [show -γ*r = -(γ*r) by ring,Real.exp_neg]
    rw [one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (show (0:ℝ) < 2 by norm_num)).2 hexp
  have hD₀ : 0 < D := cirIntegratedRiccati_den_pos hκ hs.le
  have hD : D ≤ 2*γ := by
    have := mul_le_mul_of_nonneg_left (hE.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (sub_nonneg.mpr hκγ)
    dsimp only [D]
    linarith only [this]
  have hγUp : γ ≤ 2*ξ*Real.sqrt s := by
    have hh := Real.sq_sqrt hs.le
    have hpos : 0 ≤ 2*ξ*Real.sqrt s := by positivity
    apply nonneg_le_nonneg_of_sq_le_sq hpos
    nlinarith only [hγ,hLarge,congrArg (fun z => 4*ξ^2*z) hh]
  have hInt : s/(2*γ) ≤ cirIntegratedRiccati κ ξ s r := by
    change s/(2*γ) ≤ (2*s*(1-E))/D
    have hn : s ≤ 2*s*(1-E) := by nlinarith only [mul_le_mul_of_nonneg_left hE hs.le]
    exact div_le_div₀ (hs.le.trans hn) hn hD₀ hD
  refine le_trans ?_ hInt
  apply (le_div_iff₀ (mul_pos zero_lt_two hγ₀)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos (by norm_num) hξ)).2
  have hh := Real.sq_sqrt hs.le
  nlinarith only [mul_le_mul_of_nonneg_left hγUp (Real.sqrt_nonneg s),
    congrArg (fun z => 2*ξ*z) hh]
/-- A fixed positive distance from the initial time gives a square-root
lower bound on the Riccati coefficient above an explicit threshold. -/
theorem cirIntegratedRiccati_sqrt_lower_awayFromZero {κ ξ s r δ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ) (hδ : 0 < δ)
    (hr : δ/2 ≤ r) (hs : max (κ^2/(2*ξ^2)) (8/(ξ^2*δ^2)) ≤ s) :
    Real.sqrt s/(4*ξ) ≤ cirIntegratedRiccati κ ξ s r := by
  let γ := cirIntegratedRiccatiRate κ ξ s
  have hC : 0 < ξ^2*δ^2 := by positivity
  have hs₀ : 0 < s := (div_pos (by norm_num : (0:ℝ) < 8) hC).trans_le ((le_max_right _ _).trans hs)
  have hLarge : κ^2 ≤ 2*ξ^2*s := by
    have h := (div_le_iff₀ (show 0 < 2*ξ^2 by positivity)).mp ((le_max_left _ _).trans hs)
    linarith only [h]
  have hTail : 8 ≤ s*(ξ^2*δ^2) := (div_le_iff₀ hC).mp ((le_max_right _ _).trans hs)
  have hγ : γ^2 = κ^2+2*ξ^2*s := Real.sq_sqrt (by positivity)
  have hγ₀ : 0 ≤ γ := Real.sqrt_nonneg _
  have hTime₀ : 4 ≤ γ*δ := by
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hγ₀ hδ.le)
    have h := congrArg (fun z => z*δ^2) hγ
    nlinarith only [h,hTail,mul_nonneg (sq_nonneg κ) (sq_nonneg δ)]
  have hTime : 2 ≤ γ*r := by
    have h := mul_le_mul_of_nonneg_left hr hγ₀
    linarith only [h,hTime₀]
  exact cirIntegratedRiccati_sqrt_lower hκ hξ hs₀ hLarge hTime

/-- The nonpositive exponential test for the affine Laplace transform
of the integrated factor. -/
noncomputable def cirIntegratedVarianceLaplaceTest (κ θ ξ s r y : ℝ) : ℝ :=
  Real.exp (-cirIntegratedRiccati κ ξ s r*y -
    κ*θ*(∫ u in 0..r, cirIntegratedRiccati κ ξ s u))

/-- The affine verification test is bounded by one on the physical
nonnegative time and factor domain. -/
theorem cirIntegratedVarianceLaplaceTest_le_one {κ θ ξ s r y : ℝ}
    (hκ : 0 < κ) (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hy : 0 ≤ y) :
    cirIntegratedVarianceLaplaceTest κ θ ξ s r y ≤ 1 := by
  rw [cirIntegratedVarianceLaplaceTest,Real.exp_le_one_iff]
  have hI : 0 ≤ ∫ u in 0..r, cirIntegratedRiccati κ ξ s u :=
    intervalIntegral.integral_nonneg hr fun u hu => cirIntegratedRiccati_nonneg hκ hs hu.1
  have hU := mul_nonneg (cirIntegratedRiccati_nonneg (ξ := ξ) hκ hs hr) hy
  have hF := mul_nonneg (mul_nonneg hκ.le hθ) hI
  linarith only [hU,hF]

/-- At time zero the affine verification test is exactly one. -/
@[simp] theorem cirIntegratedVarianceLaplaceTest_at_zero (κ θ ξ s y : ℝ) :
    cirIntegratedVarianceLaplaceTest κ θ ξ s 0 y = 1 := by
  simp [cirIntegratedVarianceLaplaceTest]

/-- The two factor derivatives and the time derivative satisfy the
killed CIR backward equation with potential (s y). -/
theorem cirIntegratedVarianceLaplaceTest_backward {κ θ ξ s : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (r y : ℝ) :
    let U := cirIntegratedRiccati κ ξ s r
    let H := cirIntegratedVarianceLaplaceTest κ θ ξ s r
    HasDerivAt H (-U*H y) y ∧
    HasDerivAt (fun z => -U*H z) (U^2*H y) y ∧
    HasDerivAt (fun t => cirIntegratedVarianceLaplaceTest κ θ ξ s t y)
      (κ*(θ-y)*(-U*H y)+ξ^2*y/2*(U^2*H y)-s*y*H y) r := by
  let U := cirIntegratedRiccati κ ξ s
  let H := cirIntegratedVarianceLaplaceTest κ θ ξ s r
  let A := fun t => ∫ u in 0..t, U u
  have hH (z : ℝ) : HasDerivAt H (-U r*H z) z := by
    have hh := ((((hasDerivAt_id z).const_mul (-U r)).sub_const (κ*θ*A r))).exp
    convert hh using 1
    · rfl
    · change -U r*H z = H z*(-U r*1)
      ring
  have hH₂ := (hH y).const_mul (-U r)
  have hU := hasDerivAt_cirIntegratedRiccati (ξ := ξ) hκ hs
  have hC : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hA : HasDerivAt A (U r) r :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have hTime := (((hU r).neg.mul_const y).sub (hA.const_mul (κ*θ))).exp
  refine ⟨hH y,?_,?_⟩
  · convert hH₂ using 1
    ring
  · convert hTime using 1
    · rfl
    · change κ*(θ-y)*(-U r*H y)+ξ^2*y/2*(U r^2*H y)-s*y*H y =
        H y*(-(s-κ*U r-ξ^2/2*(U r)^2)*y-κ*θ*U r)
      ring

/-- Above the explicit large-frequency threshold, the CIR affine test
decays exponentially in the square root of the Laplace parameter. -/
theorem cirIntegratedVarianceLaplaceTest_sqrt_decay {κ θ ξ s r δ y : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ) (hδ : 0 < δ)
    (hr : δ ≤ r) (hy : 0 ≤ y) (hs : max (κ^2/(2*ξ^2)) (8/(ξ^2*δ^2)) ≤ s) :
    cirIntegratedVarianceLaplaceTest κ θ ξ s r y ≤
      Real.exp (-(κ*θ*δ/(8*ξ))*Real.sqrt s) := by
  let U := cirIntegratedRiccati κ ξ s
  let M := Real.sqrt s/(4*ξ)
  have hδr : δ/2 ≤ r := (half_le_self hδ.le).trans hr
  have hs₀ : 0 < s := (div_pos (by norm_num : (0:ℝ) < 8)
    (show 0 < ξ^2*δ^2 by positivity)).trans_le ((le_max_right _ _).trans hs)
  have hC : Continuous U := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_cirIntegratedRiccati (ξ := ξ) hκ hs₀.le t).continuousAt
  have hBound (u : ℝ) (hu : u ∈ Icc (δ/2) r) : M ≤ U u :=
    cirIntegratedRiccati_sqrt_lower_awayFromZero hκ hξ hδ hu.1 hs
  have hLong : (r-δ/2)*M ≤ ∫ u in (δ/2)..r, U u := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hδr (intervalIntegrable_const (c := M))
      (hC.intervalIntegrable _ _) hBound
    rwa [intervalIntegral.integral_const,smul_eq_mul] at h
  have hShort : 0 ≤ ∫ u in 0..(δ/2), U u :=
    intervalIntegral.integral_nonneg (by positivity) fun u hu =>
      cirIntegratedRiccati_nonneg hκ hs₀.le hu.1
  have hInt : (δ/2)*M ≤ ∫ u in 0..r, U u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 (δ/2))
      (hC.intervalIntegrable (δ/2) r)]
    have hm : 0 ≤ M := by positivity
    have h := mul_le_mul_of_nonneg_right (show δ/2 ≤ r-δ/2 by linarith only [hr]) hm
    linarith only [h,hShort,hLong]
  rw [cirIntegratedVarianceLaplaceTest]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hInt (mul_nonneg hκ.le hθ.le)
  have hUy := mul_nonneg (cirIntegratedRiccati_nonneg (ξ := ξ) hκ hs₀.le (hδ.le.trans hr)) hy
  have he : κ*θ*(δ/2*M) = κ*θ*δ/(8*ξ)*Real.sqrt s := by
    dsimp only [M]
    ring
  rw [he] at h
  linarith only [h,hUy]

/-- Backward test on time, the current CIR factor, and its cumulative
integral. The last coordinate has drift equal to the current factor. -/
noncomputable def cirIntegratedVarianceBackwardTest (κ θ ξ s R t y a : ℝ) : ℝ :=
  Real.exp (-s*a)*cirIntegratedVarianceLaplaceTest κ θ ξ s (R-t) y

/-- The time derivative plus the extended CIR generator for the
backward test. The accumulated factor has drift `y`. -/
noncomputable def cirIntegratedVarianceBackwardResidual (κ θ ξ s R t y a : ℝ) : ℝ :=
  let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
  deriv (fun u => F u y a) t +
    κ*(θ-y)*deriv (fun z => F t z a) y +
    ξ^2*y/2*deriv (fun z => deriv (fun w => F t w a) z) y +
    y*deriv (F t y) a

/-- The actual extended generator annihilates the backward test. This
uses the CIR factor's drift and variance and the cumulative coordinate's
finite-variation drift. -/
theorem cirIntegratedVarianceBackwardTest_generator_cancel {κ θ ξ s : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (R t y a : ℝ) :
    cirIntegratedVarianceBackwardResidual κ θ ξ s R t y a = 0 := by
  let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
  let U := cirIntegratedRiccati κ ξ s (R-t)
  let H := cirIntegratedVarianceLaplaceTest κ θ ξ s (R-t)
  let Z := Real.exp (-s*a)
  let B := κ*(θ-y)*(-U*H y)+ξ^2*y/2*(U^2*H y)-s*y*H y
  have h (z : ℝ) := cirIntegratedVarianceLaplaceTest_backward (θ := θ) (ξ := ξ) hκ hs (R-t) z
  have hY (z : ℝ) : HasDerivAt (fun w => F t w a) (Z*(-U*H z)) z := (h z).1.const_mul Z
  have hYEq : deriv (fun w => F t w a) = fun z => Z*(-U*H z) :=
    funext fun z => (hY z).deriv
  have hYY : HasDerivAt (fun z => Z*(-U*H z)) (Z*(U^2*H y)) y :=
    (h y).2.1.const_mul Z
  have ht : HasDerivAt (fun u => F u y a) (Z*(-B)) t := by
    have hh := (((h y).2.2.comp t ((hasDerivAt_id t).const_sub R)).const_mul Z)
    convert hh using 1
    · rfl
    · change Z*(-B) = Z*(B*(-1))
      ring
  have hA : HasDerivAt (F t y) ((Z*(-s))*H y) a := by
    have hh := (((hasDerivAt_id a).const_mul (-s)).exp.mul_const (H y))
    convert hh using 1
    · rfl
    · change (Z*(-s))*H y = (Z*(-s*1))*H y
      ring
  change deriv (fun u => F u y a) t + κ*(θ-y)*deriv (fun z => F t z a) y +
    ξ^2*y/2*deriv (fun z => deriv (fun w => F t w a) z) y + y*deriv (F t y) a = 0
  rw [ht.deriv,hYEq,hYY.deriv,hA.deriv]
  dsimp only [B]
  ring

/-- The expected Itô balance on the actual CIR factor and its
accumulated integral yields the affine Laplace transform. The
backward residual vanishes pointwise, including at the endpoints. -/
theorem cirIntegratedVariance_laplace_eq_of_expected_ito
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ → Ω → ℝ) {κ θ ξ s R y : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hInit : ∀ᵐ ω ∂μ, Y 0 ω = y)
    (hIto :
      let A := fun t ω => ∫ u in 0..t, Y u ω
      let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
      (∫ ω, F R (Y R ω) (A R ω) ∂μ) =
        (∫ ω, F 0 (Y 0 ω) (A 0 ω) ∂μ) +
          ∫ t in 0..R, ∫ ω, cirIntegratedVarianceBackwardResidual κ θ ξ s R t (Y t ω) (A t ω) ∂μ) :
    (∫ ω, Real.exp (-((∫ u in 0..R, Y u ω)*s)) ∂μ) =
      cirIntegratedVarianceLaplaceTest κ θ ξ s R y := by
  let A := fun t ω => ∫ u in 0..t, Y u ω
  let F := cirIntegratedVarianceBackwardTest κ θ ξ s R
  have hFin (ω : Ω) : F R (Y R ω) (A R ω) = Real.exp (-(A R ω*s)) := by
    simp only [F,cirIntegratedVarianceBackwardTest,sub_self,cirIntegratedVarianceLaplaceTest_at_zero,mul_one]
    rw [show -s*A R ω = -(A R ω*s) by ring]
  have hStart : (fun ω => F 0 (Y 0 ω) (A 0 ω)) =ᵐ[μ]
      fun _ => cirIntegratedVarianceLaplaceTest κ θ ξ s R y := by
    filter_upwards [hInit] with ω hw
    simp only [F,A,cirIntegratedVarianceBackwardTest,hw,intervalIntegral.integral_same,
      mul_zero,Real.exp_zero,one_mul,sub_zero]
  change (∫ ω, F R (Y R ω) (A R ω) ∂μ) =
    (∫ ω, F 0 (Y 0 ω) (A 0 ω) ∂μ) +
      ∫ t in 0..R, ∫ ω, cirIntegratedVarianceBackwardResidual κ θ ξ s R t (Y t ω) (A t ω) ∂μ at hIto
  simp only [hFin,integral_congr_ae hStart,cirIntegratedVarianceBackwardTest_generator_cancel hκ hs,
    integral_zero,intervalIntegral.integral_zero,add_zero] at hIto
  simpa [A] using hIto

/-- The integrated factor has every inverse moment once the affine
Laplace formula is known for its law. The bound is uniform over all
maturities at least `δ` with common physical parameters. -/
theorem cirIntegratedVariance_inverse_moment_of_laplace
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → ℝ} (hA : Measurable A) (hPos : ∀ᵐ ω ∂μ, 0 < A ω)
    {κ θ ξ R δ y p : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ)
    (hδ : 0 < δ) (hR : δ ≤ R) (hy : 0 ≤ y) (hp : 0 < p)
    (hLap : ∀ s > 0, (∫ ω, Real.exp (-(A ω*s)) ∂μ) =
      cirIntegratedVarianceLaplaceTest κ θ ξ s R y) :
    let c := κ*θ*δ/(8*ξ)
    let s₀ := max (κ^2/(2*ξ^2)) (8/(ξ^2*δ^2))
    Integrable (fun ω => (1/A ω)^p) μ ∧
      Real.Gamma p * (∫ ω, (1/A ω)^p ∂μ) ≤
        Real.exp (c*Real.sqrt s₀)*(c^(-2*p)*2*Real.Gamma (2*p)) := by
  let c := κ*θ*δ/(8*ξ)
  let s₀ := max (κ^2/(2*ξ^2)) (8/(ξ^2*δ^2))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hLap' (s : ℝ) (hs : 0 < s) :
      (∫ ω, Real.exp (-(A ω*s)) ∂μ) ≤ Real.exp (c*Real.sqrt s₀)*Real.exp (-c*Real.sqrt s) := by
    rw [hLap s hs]
    by_cases h : s₀ ≤ s
    · refine (cirIntegratedVarianceLaplaceTest_sqrt_decay hκ hθ hξ hδ hR hy h).trans ?_
      have he : 1 ≤ Real.exp (c*Real.sqrt s₀) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Real.sqrt_nonneg _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Real.exp_pos (-c*Real.sqrt s)).le
    · refine (cirIntegratedVarianceLaplaceTest_le_one hκ hθ.le hs.le (hδ.le.trans hR) hy).trans ?_
      rw [← Real.exp_add,Real.one_le_exp_iff]
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) hc.le
      linarith only [h]
  exact DufetelleMath.Probability.inverse_moment_of_sqrt_laplace_envelope μ hA hPos hp hc hLap'

end DufetelleMath.MathematicalFinance
