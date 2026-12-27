/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRatioPaths
import DufetelleMath.MathematicalFinance.CIRLightReferenceFamilies

/-! The two actual reference paths and their matched reactions on band zero. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
variable (T : Icc (0 : ℝ) T₀) (hT : 0 < T.val) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (hj : j = 0)

include hj hT in
/-- On every initial interval the compensating reaction is exactly the
logarithmic time derivative of the price ratio. -/
theorem cirCompensatedGaussian_movingReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) (hT₀ : 0 < T₀) :
    HasCIRMovingLightReference hν hr ξ j a (cirGaussianLogScoreJet ha.le hb.le hT₀.le)
      (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν) false
      (cirGaussianCompensatedPriceDensityAt a b)
      (cirCompensatedJetEquation hν hr ξ ha hb.le j T.prop.1) := by
  subst j
  have hbnd := exists_cirGaussianMassPriceProfile_bound ha hb.le T.val
  have hp := isCIRMovingRatio_of_paths hT (cirGaussianMassPriceProfile a b)
    (cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le 0)
    (cirGaussianCompensatedReactionPath ha.le hb.le) (M := hbnd.choose)
    (fun t _ => contDiff_cirGaussianMassPriceProfile hb.le a t)
    (fun t ht => hbnd.choose_spec.2 ⟨t,ht⟩)
    (fun x => (continuous_cirGaussianMassPriceProfile hb.le a x).continuousOn)
    (deriv_cirGaussianMassPriceProfile ha hb.le)
    (hasDerivAt_cirGaussianMassPriceProfile_time ha hb.le)
  refine ⟨_,_,hp,fun _ _ _ => rfl,?_⟩
  have hbases := cirCompensatedGaussian_localBaseGarding_slices ha hb hν hr hξ ha₀ hT₀.le
  have h := hbases.choose_spec.choose_spec.2.2
  intro g f he
  have hEq := cirCompensatedJetEquation_light_ae hν hr ξ 0 ha hb.le T.prop.1 g f he
  refine (hEq.and (ae_restrict_mem measurableSet_Ioc)).mono fun t htime => ?_
  have ht := htime.1
  have hIt := htime.2
  have hin : t ∈ Icc (0 : ℝ) T.val := ⟨hIt.1.le,hIt.2⟩
  let z := projIcc 0 T.val T.prop.1 t
  have hz : z.val = t := congrArg Subtype.val (projIcc_of_mem T.prop.1 hin)
  have co := h T z 0
  let q := cirGaussianLogScoreJet ha.le hb.le hT₀.le
  let c := cirGaussianCovarianceJet ha.le hb.le hT₀.le ν
  have hD (x : ℝ) := (co.2.2.1 x).trans (congrArg (fun u => a/2*(1 + q 0 u x)) hz)
  have hC (x : ℝ) := (co.2.2.2.1 x).trans (congrArg (fun u => c 0 u x) hz)
  have hL (x : ℝ) := (co.2.2.2.2 x).trans (congrArg (fun u => cirPriceBandScore 0 x - q 0 u x) hz)
  refine hasCIRMovingLightReferenceAt_of_profiles hν hr ξ 0 a _ _ _ _ false
    (g.val.1 t) (g.val.2 t) (f t) _ _ _ _ _ ?_ (fun _ => rfl) co.2.1 hD hC hL ?_ ht
  · intro x
    have hd := deriv_cirGaussianMassPriceProfile ha hb.le z
    exact (congrArg (fun u => deriv (cirGaussianMassPriceProfile a b u) x) hz.symm).trans
      ((hd x).trans (congrArg (fun u => -cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le 0 z x *
        cirGaussianMassPriceProfile a b u x) hz))
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro U hU hX hY
  exact cirGaussianCompensated_localSpatialForm_constant_one_zero hν hr 0 false ha hb.le hξ
    z 0 U hU hX hY

include hj hT in
/-- Under pointwise time regularity the stationary ratio has zero
time derivative on every initial interval. -/
theorem cirPointwiseStationary_movingReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRMovingLightReference hν hr ξ j a (cirStationaryPriceScoreJet b)
      (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ) true
      (fun _ => cirStationaryPriceDensity b)
      (cirPointwiseStationaryJetEquation ha hb.le hν hr ξ j T.prop.1
        (fun z => ρ (initialIntervalTimeInclusion T.prop.2 z))) := by
  subst j
  have hbnd := exists_cirStationaryMassPriceProfile_bound hb.le
  have hp := isCIRMovingRatio_of_paths hT (fun _ => cirStationaryMassPriceProfile b)
    (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) 0) 0 (M := hbnd.choose)
    (fun _ _ => contDiff_cirStationaryMassPriceProfile b)
    (fun _ _ => hbnd.choose_spec.2) (fun _ => continuousOn_const)
    (deriv_cirStationaryMassPriceProfile hb.le)
    (fun t _ => hasDerivAt_cirStationaryMassPriceProfile_time b t.val)
  refine ⟨_,_,hp,fun _ _ _ => rfl,?_⟩
  have hbases := cirPointwiseStationary_baseSlices ha hb hν hr hξ hr₀ hr₁ hT₀.le ρ hρb ha₀ s hρ hρB
  have h := hbases.choose_spec.choose_spec.2.2
  intro g f he
  let incl := initialIntervalTimeInclusion T.prop.2
  let ρT := fun z => ρ (incl z)
  have hEq := cirPointwiseStationaryJetEquation_light_ae ha hb.le hν hr ξ 0 T.prop.1 ρT
    (fun z => hρb (incl z)) (fun x => (ht x).comp incl.continuous) s hs hM
    (fun k hk z => hρ k hk (incl z)) (fun k hk z => hρB k hk (incl z)) f g he
  refine (hEq.and (ae_restrict_mem measurableSet_Ioc)).mono fun t htime => ?_
  have heq := htime.1
  have hIt := htime.2
  have hin : t ∈ Icc (0 : ℝ) T.val := ⟨hIt.1.le,hIt.2⟩
  let z := projIcc 0 T.val T.prop.1 t
  have hz : z.val = t := congrArg Subtype.val (projIcc_of_mem T.prop.1 hin)
  have co := h T z 0
  let q := cirStationaryPriceScoreJet b
  let c := cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ
  have hD (x : ℝ) := (co.2.2.1 x).trans (congrArg (fun u => a/2*(1 + q 0 u x)) hz)
  have hC (x : ℝ) := (co.2.2.2.1 x).trans (congrArg (fun u => c 0 u x) hz)
  have hL (x : ℝ) := (co.2.2.2.2 x).trans (congrArg (fun u => cirPriceBandScore 0 x - q 0 u x) hz)
  refine hasCIRMovingLightReferenceAt_of_profiles hν hr ξ 0 a _ _ _ _ true
    (g.val.1 t) (g.val.2 t) (f t) _ _ _ _ _ (deriv_cirStationaryMassPriceProfile hb.le z) (fun _ => rfl) co.2.1 hD hC hL ?_ heq
  simp only [↓reduceIte]
  apply Lp.ext
  exact (cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae 0 hν hr false 0).trans
    (Lp.coeFn_zero _ _ _).symm

end DufetelleMath.MathematicalFinance
