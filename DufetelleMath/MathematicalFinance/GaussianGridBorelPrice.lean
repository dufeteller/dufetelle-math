/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianFixingsBackgroundDensity
import Foundations.Analysis.IntegratedDensityTaylor
import DufetelleMath.MathematicalFinance.RelativeProductScores

/-! Taylor estimates for bounded Borel payoffs of nonlinear Gaussian fixing paths. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace DufetelleMath.MathematicalFinance

/-- The Borel price on a finite grid of nonlinear Gaussian transitions
has the product score and the Taylor remainder given by its second
density variation budget, with the background retained in the law. -/
theorem abs_gaussian_grid_borel_price_taylor_remainder_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (J : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
    (hF : ∀ t e k x z, HasDerivAt (F t e k x) (J t e k x z) z)
    (hJ : ∀ t e k x z, 0 < J t e k x z)
    (hm : ∀ t k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => F t z.1 k z.2.1 z.2.2))
    (p : ℝ → E → (k : ℕ) → ((Fin k → ℝ) × ℝ) → ℝ)
    (hp : ∀ t e k x y, p t e k (x,y) =
      gaussianTransportDensity ((F t e k x).symm y) (J t e k x ((F t e k x).symm y)))
    (hpm : ∀ t k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => p t z.1 k z.2))
    (S T : Fin n → ℝ → E × (Fin n → ℝ) → ℝ)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B M : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let ν := (μ.map ξ).prod (volume : Measure (Fin n → ℝ))
    let cell := fun i t (x : E × (Fin n → ℝ)) =>
      p t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    let D := fun t x => ∏ i,cell i t x
    let source := fun t x => D t x*(∑ i,S i t x)
    let curvature := fun t x => D t x*((∑ i,S i t x)^2+∑ i,(T i t x-(S i t x)^2))
    let law := fun t => μ.map (fun ω => (ξ ω,gaussianTerminalFixings (F t (ξ ω)) n (Z ω)))
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x i,
      HasDerivAt (fun s => cell i s x) (cell i t x*S i t x) t ∧
      HasDerivAt (fun s => cell i s x*S i s x) (cell i t x*T i t x) t) →
    (∀ᵐ x ∂ν, AbsolutelyContinuousOnInterval (fun t => D t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => source t x) 0 1) →
    Integrable (source 0) ν → Measurable (Function.uncurry curvature) →
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (curvature t) ν ∧ (∫ x,|curvature t x| ∂ν) ≤ M) →
    |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*source 0 x ∂ν)| ≤ B*M/2 := by
  intro ν cell D source curvature law hJets hAC hSource hCurve hBudget
  have hCell (i : Fin n) (t : ℝ) (x : E × (Fin n → ℝ)) : 0 < cell i t x := by
    dsimp only [cell]
    rw [hp]
    exact div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (hJ ..)
  have hP (t : ℝ) : Measurable (D t) := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    let π (x : E × (Fin n → ℝ)) : E × ((Fin i.val → ℝ) × ℝ) :=
      (x.1,(fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i))
    have hπ : Measurable π := measurable_fst.prodMk ((Measurable.of_eval (fun j : Fin i.val =>
      (measurable_pi_apply (⟨j.val,j.isLt.trans i.isLt⟩ : Fin n)).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
    exact (hpm t i.val).comp hπ
  have hD₀ (t : ℝ) (x : E × (Fin n → ℝ)) : 0 ≤ D t x :=
    Finset.prod_nonneg (fun i _ => (hCell i t x).le)
  have hProb (t : ℝ) : law t = ν.withDensity (fun x => ENNReal.ofReal (D t x)) := by
    have hMap := map_gaussian_fixings_with_background μ n ξ Z hξ hZ hInd hLaw
      (F t) (J t) (hF t) (hJ t) (hm t) (fun e k y => ENNReal.ofReal (p t e k y))
      (fun e k x y => congrArg ENNReal.ofReal (hp t e k x y)) (fun k => (hpm t k).ennreal_ofReal)
    change law t = _
    rw [show law t = _ from hMap]
    congr 1
    funext x
    rw [gaussianTerminalFixingsDensity_eq_prod,ENNReal.ofReal_prod_of_nonneg (fun i _ => (hCell i t x).le)]
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E × (Fin n → ℝ)) :
      HasDerivAt (fun s => D s x) (source t x) t ∧
        HasDerivAt (fun s => source s x) (curvature t x) t :=
    hasDerivAt_product_relative_scores (fun i s => cell i s x) (fun i s => S i s x)
      (fun i s => T i s x) t (fun i => (hCell i t x).ne')
      (fun i => (hJets t ht x i).1) (fun i => (hJets t ht x i).2)
  have hProbability : ∀ t, IsProbabilityMeasure (law t) := fun _ => inferInstance
  exact Analysis.abs_borel_expectation_taylor_remainder_of_density ν law D source curvature
    hP hD₀ hProb hPay hB₀ hB hDeriv hAC hSource hCurve hBudget

end DufetelleMath.MathematicalFinance
