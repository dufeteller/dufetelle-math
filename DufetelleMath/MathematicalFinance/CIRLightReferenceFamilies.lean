/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightReference
import DufetelleMath.MathematicalFinance.CIRCompensatedBaseSlices
import DufetelleMath.MathematicalFinance.CIRCompensatedJetSystem
import DufetelleMath.MathematicalFinance.CIRCompensatedLightEquation
import DufetelleMath.MathematicalFinance.CIRStationaryBaseSlices

/-! The two physical light equations and their common initial-interval bounds. -/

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
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- For every initial restriction of the compensated equation, the
reference form annihilates the constant state with the same coefficients
that realize the light equation and the Gårding estimate. -/
theorem cirCompensatedGaussian_lightReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) (hT₀ : 0 < T₀) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ (T : I) (j : ℤ),
      HasCIRLightReference hν hr ξ (j : ℝ) a (cirGaussianLogScoreJet ha.le hb.le hT₀.le)
        (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν) κ β false
        (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ T j) := by
  intro inst₀ inst₁
  obtain ⟨κ,β,hκ,hβ,h⟩ :=
    cirCompensatedGaussian_localBaseGarding_slices ha hb hν hr hξ ha₀ hT₀.le
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T j g f he
  have hEq := cirCompensatedJetEquation_light_ae hν hr ξ (j : ℝ) ha hb.le T.prop.1 g f he
  filter_upwards [hEq,ae_restrict_mem measurableSet_Ioc] with t ht hIt
  have hin : t ∈ Icc (0 : ℝ) T.val := ⟨hIt.1.le,hIt.2⟩
  let z := projIcc 0 T.val T.prop.1 t
  have hz : z.val = t := congrArg Subtype.val (projIcc_of_mem T.prop.1 hin)
  have co := h T z (j : ℝ)
  let q := cirGaussianLogScoreJet ha.le hb.le hT₀.le
  let c := cirGaussianCovarianceJet ha.le hb.le hT₀.le ν
  have hD (x : ℝ) := (co.2.2.1 x).trans (congrArg (fun u => a/2*(1 + q 0 u x)) hz)
  have hC (x : ℝ) := (co.2.2.2.1 x).trans (congrArg (fun u => c 0 u x) hz)
  have hL (x : ℝ) := (co.2.2.2.2 x).trans (congrArg (fun u => cirPriceBandScore j x - q 0 u x) hz)
  refine hasCIRLightReferenceAt_of_profiles hν hr ξ (j : ℝ) a _ _ κ β false
    (g.val.1 t) (g.val.2 t) (f t) _ _ _ _ _ co.1 co.2.1 hD hC hL ?_ ht
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro U hU hX hY
  exact cirGaussianCompensated_localSpatialForm_constant_one_zero hν hr (j : ℝ) false ha hb.le hξ
    z 0 U hU hX hY

/-- The light equation for the stationary family uses the given pointwise
time-continuous correlation and has zero reaction on each initial interval. -/
theorem cirPointwiseStationary_lightReference (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ (T : I) (j : ℤ),
      HasCIRLightReference hν hr ξ (j : ℝ) a (cirStationaryPriceScoreJet b)
        (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ) κ β true
        (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ T j) := by
  intro inst₀ inst₁
  obtain ⟨κ,β,hκ,hβ,h⟩ :=
    cirPointwiseStationary_baseSlices ha hb hν hr hξ hr₀ hr₁ hT₀.le ρ hρb ha₀ s hρ hρB
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T j g f he
  let incl := initialIntervalTimeInclusion T.prop.2
  let ρT := fun z => ρ (incl z)
  have hEq := cirPointwiseStationaryJetEquation_light_ae ha hb.le hν hr ξ (j : ℝ) T.prop.1 ρT
    (fun z => hρb (incl z)) (fun x => (ht x).comp incl.continuous) s hs hM
    (fun k hk z => hρ k hk (incl z)) (fun k hk z => hρB k hk (incl z)) f g he
  filter_upwards [hEq,ae_restrict_mem measurableSet_Ioc] with t heq hIt
  have hin : t ∈ Icc (0 : ℝ) T.val := ⟨hIt.1.le,hIt.2⟩
  let z := projIcc 0 T.val T.prop.1 t
  have hz : z.val = t := congrArg Subtype.val (projIcc_of_mem T.prop.1 hin)
  have co := h T z (j : ℝ)
  let q := cirStationaryPriceScoreJet b
  let c := cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ
  have hD (x : ℝ) := (co.2.2.1 x).trans (congrArg (fun u => a/2*(1 + q 0 u x)) hz)
  have hC (x : ℝ) := (co.2.2.2.1 x).trans (congrArg (fun u => c 0 u x) hz)
  have hL (x : ℝ) := (co.2.2.2.2 x).trans (congrArg (fun u => cirPriceBandScore j x - q 0 u x) hz)
  refine hasCIRLightReferenceAt_of_profiles hν hr ξ (j : ℝ) a _ _ κ β true
    (g.val.1 t) (g.val.2 t) (f t) _ _ _ _ _ co.1 co.2.1 hD hC hL ?_ heq
  simp only [↓reduceIte]
  apply Lp.ext
  exact (cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae (j : ℝ) hν hr false 0).trans
    (Lp.coeFn_zero _ _ _).symm

end DufetelleMath.MathematicalFinance
