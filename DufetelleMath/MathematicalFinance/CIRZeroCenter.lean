/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities
import DufetelleMath.MathematicalFinance.CIRCompensatedGammaCompactSlices
import DufetelleMath.MathematicalFinance.CIRConstantStateGraph
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import DufetelleMath.MathematicalFinance.CIRStationaryBoundedPricePath
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The compensated Gaussian reference is a stationary state of the relative
local equation, including the localization score and reaction. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem localizedDriftCancellation (j : ℝ) (η : Measure ℝ) [IsFiniteMeasure η]
    (D L q : ℝ → ℝ) (hcD : Continuous D) (hcL : Continuous L) (hcq : Continuous q)
    (h : ∀ x, HasDerivAt (fun z => cirPriceBandWeight j z * D z)
      (cirPriceBandWeight j x * (D x * L x + q x)) x)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    let μ := (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)).prod η
    (∫ z, D z.1 * (fderiv ℝ v z (1,0) + L z.1 * v z) ∂μ) +
      (∫ z, q z.1 * v z ∂μ) = 0 := by
  intro μ
  let w := cirPriceBandWeight j
  let W := volume.withDensity (ENNReal.ofReal ∘ w)
  have hw : Continuous w := by unfold w cirPriceBandWeight; fun_prop
  let : IsLocallyFiniteMeasure W := IsLocallyFiniteMeasure.withDensity_ofReal hw
  let A (z : ℝ × ℝ) := D z.1 * (fderiv ℝ v z (1,0) + L z.1 * v z)
  let C (z : ℝ × ℝ) := q z.1 * v z
  have hA : Continuous A := (hcD.comp continuous_fst).mul
    (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hcL.comp continuous_fst).mul hv.continuous))
  have hC : Continuous C := (hcq.comp continuous_fst).mul hv.continuous
  have sA : HasCompactSupport A := ((hs.fderiv_apply ℝ (1,0)).add hs.mul_left).mul_left
  have sC : HasCompactSupport C := hs.mul_left
  have iA : Integrable A (W.prod η) := hA.integrable_of_hasCompactSupport sA
  have iC : Integrable C (W.prod η) := hC.integrable_of_hasCompactSupport sC
  have hLeb (g : ℝ → ℝ) : (∫ x, g x ∂W) = ∫ x, w x * g x := by
    change (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (w x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      have hp : 0 ≤ w x := (Real.exp_pos _).le
      change (ENNReal.ofReal (w x)).toReal • g x = w x * g x
      rw [ENNReal.toReal_ofReal hp, smul_eq_mul])
  have zeroY (y : ℝ) : (∫ x, A (x,y) + C (x,y) ∂W) = 0 := by
    rw [hLeb]
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => w x * D x * v (x,y)) ?_ ?_ ?_
    · intro x
      have hv' : HasDerivAt (fun s => v (s,y)) (fderiv ℝ v (x,y) (1,0)) x :=
        (hv.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      refine ((h x).mul hv').congr_deriv ?_
      dsimp only [A,C,w]
      ring
    · exact (hw.mul ((hA.add hC).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (hasCompactSupport_cirPriceSlice (sA.add sC) y).mul_left
    · exact ((hw.mul hcD).mul (hv.continuous.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (hasCompactSupport_cirPriceSlice hs y).mul_left
  change (∫ z, A z ∂W.prod η) + (∫ z, C z ∂W.prod η) = 0
  rw [← integral_add iA iC, integral_prod_symm (fun z => A z + C z) (iA.add iC)]
  simp [zeroY]

/-- At every time, including the initial time, the derivative of the localized
drift is exactly the sum of the score and reaction contributions. -/
theorem hasDerivAt_cirGaussianCompensated_localizedDrift {a b T : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (j : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun z => cirPriceBandWeight j z * cirGaussianCompensatedDriftPath ha hb t z)
      (cirPriceBandWeight j x * (cirGaussianCompensatedDriftPath ha hb t x *
        cirGaussianCompensatedOperatorPriceScorePath ha hb j t x +
        cirGaussianCompensatedReactionPath ha hb t x)) x := by
  have hw : HasDerivAt (cirPriceBandWeight j) (cirPriceBandWeight j x * cirPriceBandScore j x) x := by
    have h := (cirPriceBandWeight_logDeriv j x).1.exp
    have he : (fun y => Real.exp (Real.log (cirPriceBandWeight j y))) = cirPriceBandWeight j :=
      funext fun y => Real.exp_log (Real.exp_pos _)
    rw [he, Real.exp_log (show 0 < cirPriceBandWeight j x from Real.exp_pos _)] at h
    exact h
  let R (k : ℕ) (z : ℝ) := cirGaussianCompensatedPriceDensity_jetRatio b k (a*t) z
  have hD : HasDerivAt (cirGaussianCompensatedDriftPath ha hb t)
      ((a/2)*(R 2 x-R 1 x*R 1 x)) x :=
    ((hasDerivAt_cirGaussianCompensatedPriceDensity_jetRatio hb 1 (a*t) x).const_add 1).const_mul (a/2)
  refine (hw.mul hD).congr_deriv ?_
  rw [cirGaussianCompensatedDriftPath_apply, cirGaussianCompensatedOperatorPriceScorePath_apply,
    cirGaussianCompensatedReactionPath_apply]
  dsimp only [R]
  ring

private theorem localizedDriftScalar {ν rate y : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hy : 0 < y)
    (D L dx v : ℝ) :
    (D * (rate*y/ν) + D/ν * (ν-rate*y)) / Real.sqrt (rate*y/ν) *
      (Real.sqrt (rate*y/ν) * dx + L * Real.sqrt (rate*y/ν) * v) =
    D * (dx + L * v) := by
  have hp := Real.sqrt_pos.mpr (div_pos (mul_pos hr hy) hν)
  rw [show D * (rate*y/ν) + D/ν * (ν-rate*y) = D by field_simp; ring]
  field_simp

noncomputable local instance cirZeroCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirZeroCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate a b T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe

/-- The compensated drift and covariance cancel the local spatial form on
the constant state, first on interior tests and then on the closed graph.
No particular representative of the bounded coefficients is required. -/
theorem cirLocalSpatialForm_constant_one_zero_of_ae
    (ξ : ℝ) (A D c L σ q : B) (U : V)
    (hU : S 0 U =ᵐ[μe] (1 : (ℝ × ℝ) → ℝ)) (hX : S 1 U = 0) (hY : S 2 U = 0)
    (d l r : ℝ → ℝ) (hd : Continuous d) (hl : Continuous l) (hr' : Continuous r)
    (h : ∀ x, HasDerivAt (fun z => cirPriceBandWeight j z * d z)
      (cirPriceBandWeight j x * (d x * l x + r x)) x)
    (hD : D =ᵐ[μe] fun z => d z.1) (hc : c =ᵐ[μe] fun z => d z.1/ν)
    (hL : L =ᵐ[μe] fun z => l z.1) (hq : q =ᵐ[μe] fun z => r z.1) :
    cirLocalSpatialForm hν hr ξ j heavy A D c L σ q U = 0 := by
  let F := cirLocalSpatialForm hν hr ξ j heavy A D c L σ q U
  apply ContinuousLinearMap.ext
  intro v
  change F v = 0
  refine (denseRange_cirInteriorTestOnGraph ν rate μe).induction_on v
    (isClosed_eq F.continuous continuous_const) ?_
  intro φ
  have hu : ContDiff ℝ ∞ φ.val ∧ HasCompactSupport φ.val ∧ tsupport φ.val ⊆ {z : ℝ × ℝ | 0 < z.2} := φ.prop
  let η := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  let w := cirInteriorTestOnGraph ν rate μe φ
  have hV : S 0 w =ᵐ[μe] φ.val := cirClosedEnergyGraph_component_on_test ν rate μe 0 φ
  have hVx : S 1 w =ᵐ[μe] fun z => Real.sqrt (rate*z.2/ν) * fderiv ℝ φ.val z (1,0) :=
    cirClosedEnergyGraph_component_on_test ν rate μe 1 φ
  change cirLocalSpatialForm hν hr ξ j heavy A D c L σ q U w = 0
  rw [cirLocalSpatialForm_integral]
  refine Eq.trans (congrArg₂ (·+·) ?_ ?_) (localizedDriftCancellation j η d l r hd hl hr' h hu.1 hu.2.1)
  · apply integral_congr_ae
    have hX' : S 1 U =ᵐ[μe] (0 : (ℝ × ℝ) → ℝ) := by rw [hX]; exact Lp.coeFn_zero ℝ 2 _
    have hY' : S 2 U =ᵐ[μe] (0 : (ℝ × ℝ) → ℝ) := by rw [hY]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy A D c U,hU,hX',hY',hD,hc,hL,hV,hVx,
      cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hFlux hs hx hy hd' hc' hl' hv hvx hz
    rw [hFlux,hs,hx,hy,hd',hc',hl',hv,hvx]
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, zero_mul, zero_add, add_zero, mul_one]
    exact localizedDriftScalar (zero_lt_one.trans hν) hr hz _ _ _ _
  · apply integral_congr_ae
    filter_upwards [hU,hq,hV] with z hs hq' hv
    rw [hs,hq',hv,Pi.one_apply,mul_one]

variable {ξ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hξ : 0 < ξ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "A₀" => BoundedContinuousFunction.const ℝ a
local notation "D₀" => cirGaussianCompensatedDriftPath (T := T) ha.le hb
local notation "C₀" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate))
local notation "L₀" => cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j
local notation "Q₀" => cirGaussianCompensatedReactionPath (T := T) ha.le hb
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j heavy (cirBoundedPriceCoefficient j g)

include hξ in
/-- The actual compensated Gaussian coefficients annihilate the constant
trial state at every time and both weights. The vertical test score can be
chosen freely since the vertical gradient of this state is zero. -/
theorem cirGaussianCompensated_localSpatialForm_constant_one_zero (t : Θ) (σ : B) (U : V)
    (hU : S 0 U =ᵐ[μe] (1 : (ℝ × ℝ) → ℝ)) (hX : S 1 U = 0) (hY : S 2 U = 0) :
    cirLocalSpatialForm hν hr ξ j heavy P[A₀] P[D₀ t] P[C₀ t] P[L₀ t] σ P[Q₀ t] U = 0 := by
  let lift := cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy
  refine cirLocalSpatialForm_constant_one_zero_of_ae hν hr j heavy ξ _ _ _ _ _ _ U hU hX hY
    (D₀ t) (L₀ t) (Q₀ t) (D₀ t).continuous (L₀ t).continuous (Q₀ t).continuous
    (hasDerivAt_cirGaussianCompensated_localizedDrift ha.le hb j t)
    (lift (D₀ t)) ?_ (lift (L₀ t)) (lift (Q₀ t))
  exact (lift (C₀ t)).mono fun z hz =>
    hz.trans (cirGaussianCompensatedCovariancePath_eq ha hb (zero_lt_one.trans hν) hr hξ t z.1)

section Light

variable (hT : 0 ≤ T) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "P₀[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

omit [IsLocallyFiniteMeasure μ₀] in
theorem cirLightBochner_eq_lift_ae (p : C(Θ,BoundedContinuousFunction ℝ ℝ)) :
    W[p] =ᵐ[τ] fun t => P₀[p (projIcc 0 T hT t)] := by
  filter_upwards [cirLightBochnerPriceCoefficient_ae hν hr j hT (cirBoundedPriceCoefficientPath j p)]
    with t ht
  exact Lp.ext (ht.trans (cirPriceCoefficientLiftWeight_ae hν hr j false _).symm)

include hξ in
/-- The order-zero light Bochner coefficients of the physical equation give
a zero local load on the constant reference state, as an identity in the
energy dual at almost every date. -/
theorem cirGaussianCompensated_lightBochner_constant_one_zero
    (U : cirClosedEnergyGraph ν rate μ₀)
    (hU : S₀ 0 U =ᵐ[μ₀] (1 : (ℝ × ℝ) → ℝ)) (hX : S₀ 1 U = 0) (hY : S₀ 2 U = 0) :
    ∀ᵐ t ∂τ, cirLocalSpatialForm hν hr ξ j false (W[ContinuousMap.const Θ A₀] t)
      (W[D₀] t) (W[C₀] t) (W[L₀] t) 0 (W[Q₀] t) U = 0 := by
  let lift := cirLightBochner_eq_lift_ae hν hr j hT
  filter_upwards [lift (ContinuousMap.const Θ A₀),lift D₀,lift C₀,lift L₀,lift Q₀]
    with t hA hD hC hL hQ
  rw [hA,hD,hC,hL,hQ]
  exact cirGaussianCompensated_localSpatialForm_constant_one_zero hν hr j false ha hb hξ
    (projIcc 0 T hT t) 0 U hU hX hY

end Light

end DufetelleMath.MathematicalFinance
