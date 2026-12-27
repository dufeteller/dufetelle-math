/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTerminalSmoothInverse
import DufetelleMath.MathematicalFinance.VarianceClockConditionalTerminalFlow
import Foundations.Analysis.IntegratedDensityTaylor
import DufetelleMath.MathematicalFinance.GaussianFixingsBackgroundDensity

/-! Relative-score Taylor bounds for smooth Gaussian fixing grids. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.MathematicalFinance

/-- Smooth monotone Gaussian cell transitions induce the product density
of their fixing vector jointly with the frozen background. -/
theorem smooth_gaussian_fixing_grid_density
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (J : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
    (hF : ∀ t e k x z, HasDerivAt (F t e k x) (J t e k x z) z)
    (hJ : ∀ t e k x z, 0 < J t e k x z)
    (hm : ∀ k, Measurable (fun z : (ℝ × E × (Fin k → ℝ)) × ℝ =>
      F z.1.1 z.1.2.1 k z.1.2.2 z.2))
    (hC : ∀ e k x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 e k x z.2))
    (density : ℝ → E → (k : ℕ) → (Fin k → ℝ) × ℝ → ℝ)
    (hDensity : ∀ t e k x y, density t e k (x,y) =
      gaussianTransportDensity ((F t e k x).symm y) (J t e k x ((F t e k x).symm y))) :
    let p : ℝ → E × (Fin n → ℝ) → ℝ := fun t x =>
      ∏ i : Fin n,density t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    let Y := fun t z => (ξ z,gaussianTerminalFixings (F t (ξ z)) n (Z z))
    let ν := (μ.map ξ).prod (volume : Measure (Fin n → ℝ))
    Measurable (Function.uncurry p) ∧ (∀ t x, 0 < p t x) ∧
    (∀ x, ContDiff ℝ 2 (fun t => p t x)) ∧
    (∀ t, Measurable (Y t)) ∧
    (∀ t, μ.map (Y t) = ν.withDensity (fun x => ENNReal.ofReal (p t x))) := by
  intro p Y ν
  let law := fun t => μ.map (Y t)
  have hmCell (k : ℕ) : Measurable (fun z : (ℝ × E × (Fin k → ℝ)) × ℝ =>
      density z.1.1 z.1.2.1 k (z.1.2.2,z.2)) := by
    have he : (fun z : (ℝ × E × (Fin k → ℝ)) × ℝ =>
        density z.1.1 z.1.2.1 k (z.1.2.2,z.2)) =
        (fun z : (ℝ × E × (Fin k → ℝ)) × ℝ =>
          gaussianTransportDensity ((F z.1.1 z.1.2.1 k z.1.2.2).symm z.2)
            (J z.1.1 z.1.2.1 k z.1.2.2 ((F z.1.1 z.1.2.1 k z.1.2.2).symm z.2))) :=
      funext (fun z => hDensity z.1.1 z.1.2.1 k z.1.2.2 z.2)
    rw [he]
    let G : ℝ × E × (Fin k → ℝ) → ℝ ≃o ℝ := fun z => F z.1 z.2.1 k z.2.2
    let jac : ℝ × E × (Fin k → ℝ) → ℝ → ℝ := fun z => J z.1 z.2.1 k z.2.2
    have hg := @measurable_gaussianTerminal_density (ℝ × E × (Fin k → ℝ))
      inferInstance G jac (hm k) (fun z r => hF z.1 z.2.1 k z.2.2 r)
    exact hg
  have hpM : Measurable (Function.uncurry p) := by
    apply Finset.measurable_prod
    intro i _
    let H := fun (z : ℝ × E × (Fin n → ℝ)) =>
      ((z.1,z.2.1,fun j : Fin i.val => z.2.2 ⟨j.val,j.isLt.trans i.isLt⟩),z.2.2 i)
    have hX : Measurable (fun z : ℝ × E × (Fin n → ℝ) => z.2.2) :=
      measurable_snd.comp measurable_snd
    have hPre : Measurable (fun (z : ℝ × E × (Fin n → ℝ)) (j : Fin i.val) =>
        z.2.2 ⟨j.val,j.isLt.trans i.isLt⟩) :=
      Measurable.of_eval (fun j => (measurable_pi_apply _).comp hX)
    have hH : Measurable H := (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hPre)).prodMk
      ((measurable_pi_apply i).comp hX)
    exact (hmCell i.val).comp hH
  have hpCell (t : ℝ) (e : E) (k : ℕ) (x : Fin k → ℝ) (y : ℝ) : 0 < density t e k (x,y) := by
    rw [hDensity]
    let g := (F t e k x).symm y
    change 0 < gaussianPDFReal 0 1 g/J t e k x g
    exact div_pos (gaussianPDFReal_pos 0 1 g one_ne_zero) (hJ t e k x g)
  have hpPos (t : ℝ) (x : E × (Fin n → ℝ)) : 0 < p t x :=
    Finset.prod_pos (fun i _ => hpCell t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩) (x.2 i))
  have hpC (x : E × (Fin n → ℝ)) : ContDiff ℝ 2 (fun t => p t x) := by
    apply contDiff_prod
    intro i _
    let history := fun j : Fin i.val => x.2 ⟨j.val,j.isLt.trans i.isLt⟩
    have hSmooth := contDiff_gaussianTerminal_density_family (fun t => F t x.1 i.val history)
      (fun t => J t x.1 i.val history) (hC x.1 i.val history)
      (fun t => hF t x.1 i.val history) (fun t => hJ t x.1 i.val history)
    have he := hSmooth.comp (contDiff_id.prodMk (contDiff_const (c := x.2 i)))
    have hEq : (fun t : ℝ => density t x.1 i.val (history,x.2 i)) =
        (fun t : ℝ => gaussianTransportDensity ((F t x.1 i.val history).symm (x.2 i))
          (J t x.1 i.val history ((F t x.1 i.val history).symm (x.2 i)))) :=
      funext (fun t => hDensity t x.1 i.val history (x.2 i))
    change ContDiff ℝ 2 (fun t : ℝ => density t x.1 i.val (history,x.2 i))
    rw [hEq]
    exact he
  have hProb (t : ℝ) : law t = ν.withDensity (fun x => ENNReal.ofReal (p t x)) := by
    have hM (k : ℕ) : Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => ((t,z.1,z.2.1),z.2.2)) :=
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have h := map_gaussian_fixings_with_background μ n ξ Z hξ hZ hInd hLaw
      (F t) (J t) (hF t) (hJ t) (fun k => (hm k).comp (hM k))
      (fun e k x => ENNReal.ofReal (density t e k x))
      (fun e k x y => congrArg ENNReal.ofReal (hDensity t e k x y)) (fun k => ((hmCell k).comp (hM k)).ennreal_ofReal)
    change law t = _
    rw [show law t = _ from h]
    congr 1
    funext x
    rw [gaussianTerminalFixingsDensity_eq_prod]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i : Fin n => fun _ =>
      (hpCell t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩) (x.2 i)).le)).symm
  refine ⟨hpM,hpPos,hpC,?_,hProb⟩
  intro t
  have hMap (k : ℕ) : Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => F t z.1 k z.2.1 z.2.2) :=
    (hm k).comp ((measurable_const.prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  exact hξ.prodMk ((measurable_gaussianTerminalFixings_background n (F t) hMap).comp (hξ.prodMk hZ))

/-- The bounded Borel price of a smooth Gaussian fixing family has the
Taylor estimate controlled by the relative density scores in the physical
law. The hypotheses on the transition maps imply the joint measurability
and time regularity of the grid density. -/
theorem abs_smooth_gaussian_fixing_price_taylor
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (J : ℝ → E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
    (hF : ∀ t e k x z, HasDerivAt (F t e k x) (J t e k x z) z)
    (hJ : ∀ t e k x z, 0 < J t e k x z)
    (hm : ∀ k, Measurable (fun z : (ℝ × E × (Fin k → ℝ)) × ℝ =>
      F z.1.1 z.1.2.1 k z.1.2.2 z.2))
    (hC : ∀ e k x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 e k x z.2))
    (density : ℝ → E → (k : ℕ) → (Fin k → ℝ) × ℝ → ℝ)
    (hDensity : ∀ t e k x y, density t e k (x,y) =
      gaussianTransportDensity ((F t e k x).symm y) (J t e k x ((F t e k x).symm y)))
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B M : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let p : ℝ → E × (Fin n → ℝ) → ℝ := fun t x =>
      ∏ i : Fin n,density t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    let law : ℝ → Measure (E × (Fin n → ℝ)) := fun t => μ.map (fun z => (ξ z,gaussianTerminalFixings (F t (ξ z)) n (Z z)))
    let S : ℝ → E × (Fin n → ℝ) → ℝ := fun t x => deriv (fun s => p s x) t/p t x
    let Q : ℝ → E × (Fin n → ℝ) → ℝ := fun t x => deriv (fun s => deriv (fun v => p v x) s) t/p t x
    Integrable (S 0) (law 0) →
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Integrable (Q t) (law t) ∧ (∫ x,|Q t x| ∂law t) ≤ M) →
    |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*S 0 x ∂law 0)| ≤ B*M/2 := by
  intro p law S Q hS hQ
  let ν := (μ.map ξ).prod (volume : Measure (Fin n → ℝ))
  let Y := fun t z => (ξ z,gaussianTerminalFixings (F t (ξ z)) n (Z z))
  obtain ⟨hpm,hpPos,hpC,hY,hProb⟩ := smooth_gaussian_fixing_grid_density μ n ξ Z hξ hZ hInd hLaw
    F J hF hJ hm hC density hDensity
  have (t : ℝ) : IsProbabilityMeasure (law t) :=
    (Measure.isProbabilityMeasure_map_iff ((hY t).aemeasurable)).mpr inferInstance
  exact DufetelleMath.Analysis.abs_borel_price_taylor_of_physical_density_scores ν law p hpm hpPos hpC
    hProb hPay hB₀ hB hS hQ

end DufetelleMath.MathematicalFinance
