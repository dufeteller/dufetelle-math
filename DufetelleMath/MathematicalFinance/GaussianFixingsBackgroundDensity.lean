/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTerminalGridDensity
import Foundations.MeasureTheory.ProductFiberDensity
import Mathlib.Probability.Independence.Basic

/-! Conditional fixing densities on a measurable background independent of the reserves. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- The recursion of actual fixings is jointly measurable in the
background and reserve vector. -/
theorem measurable_gaussianTerminalFixings_background
    {E : Type*} [MeasurableSpace E] (n : ℕ)
    (F : E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (hm : ∀ k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => F z.1 k z.2.1 z.2.2)) :
    Measurable (fun x : E × (Fin n → ℝ) => gaussianTerminalFixings (F x.1) n x.2) := by
  let S := fun (k : ℕ) (x : E × (Fin (k+1) → ℝ)) => (x.1,fun i : Fin k => x.2 i.castSucc)
  have hS (k : ℕ) : Measurable (S k) :=
    measurable_fst.prodMk (Measurable.of_eval (fun i => (measurable_pi_apply i.castSucc).comp measurable_snd))
  have hLast (k : ℕ) : Measurable (fun x : E × (Fin (k+1) → ℝ) => x.2 (Fin.last k)) :=
    (measurable_pi_apply _).comp measurable_snd
  have hFix (k : ℕ) : Measurable (fun x : E × (Fin k → ℝ) => gaussianTerminalFixings (F x.1) k x.2) := by
    induction k with
    | zero => exact measurable_snd
    | succ k hk =>
      have hP := (hk.comp (hS k)).prodMk (hLast k)
      have hI := (hm k).comp (measurable_fst.prodMk hP)
      refine Measurable.of_eval (Fin.lastCases ?_ (fun i => ?_))
      · simpa only [gaussianTerminalFixings,Fin.snoc_last,S,Function.comp_def] using hI
      · simpa only [gaussianTerminalFixings,Fin.snoc_castSucc,S,Function.comp_def] using
          (measurable_pi_apply i).comp (hk.comp (hS k))
  exact hFix n

/-- A measurable background and the independent Gaussian vector can be
retained as joint data. Conditional on the background, the fixing law
has the product density of its monotone terminal transitions. -/
theorem map_gaussian_fixings_with_background
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (J : E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
    (hF : ∀ e k x z, HasDerivAt (F e k x) (J e k x z) z)
    (hJ : ∀ e k x z, 0 < J e k x z)
    (hm : ∀ k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => F z.1 k z.2.1 z.2.2))
    (p : E → (k : ℕ) → ((Fin k → ℝ) × ℝ) → ℝ≥0∞)
    (hp : ∀ e k x y, p e k (x,y) = ENNReal.ofReal
      (gaussianTransportDensity ((F e k x).symm y) (J e k x ((F e k x).symm y))))
    (hpm : ∀ k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => p z.1 k z.2)) :
    μ.map (fun ω => (ξ ω,gaussianTerminalFixings (F (ξ ω)) n (Z ω))) =
      ((μ.map ξ).prod volume).withDensity
        (fun x : E × (Fin n → ℝ) => gaussianTerminalFixingsDensity (p x.1) n x.2) := by
  let S := fun (k : ℕ) (x : E × (Fin (k+1) → ℝ)) => (x.1,fun i : Fin k => x.2 i.castSucc)
  have hS (k : ℕ) : Measurable (S k) :=
    measurable_fst.prodMk (Measurable.of_eval (fun i => (measurable_pi_apply i.castSucc).comp measurable_snd))
  have hLast (k : ℕ) : Measurable (fun x : E × (Fin (k+1) → ℝ) => x.2 (Fin.last k)) :=
    (measurable_pi_apply _).comp measurable_snd
  have hFix (k : ℕ) := measurable_gaussianTerminalFixings_background k F hm
  have hD (k : ℕ) : Measurable (fun x : E × (Fin k → ℝ) => gaussianTerminalFixingsDensity (p x.1) k x.2) := by
    induction k with
    | zero => exact measurable_const
    | succ k hk =>
      let P := fun x : E × (Fin (k+1) → ℝ) => (fun i : Fin k => x.2 i.castSucc,x.2 (Fin.last k))
      have hmP : Measurable P := (measurable_snd.comp (hS k)).prodMk (hLast k)
      have hpP := (hpm k).comp (measurable_fst.prodMk hmP)
      have hM := (hk.comp (hS k)).mul hpP
      convert hM using 1
      funext x
      simp only [gaussianTerminalFixingsDensity,S,P,Function.comp_def,Pi.mul_apply]
  let Q := fun e z => gaussianTerminalFixings (F e) n z
  change μ.map ((fun x : E × (Fin n → ℝ) => (x.1,Q x.1 x.2)) ∘ fun ω => (ξ ω,Z ω)) = _
  rw [← Measure.map_map (measurable_fst.prodMk (hFix n)) (hξ.prodMk hZ),
    hInd.map_prod_eq_prod_map_map hξ.aemeasurable hZ.aemeasurable,hLaw]
  apply DufetelleMath.MeasureTheory.map_prod_withDensity_of_fiber_maps _ _ _ Q (hFix n) _ (hD n)
  intro e
  exact map_gaussian_terminal_fixings (F e) (J e) (hF e) (hJ e)
    (fun k => (hm k).comp measurable_prodMk_left) (p e) (hp e)
    (fun k => (hpm k).comp measurable_prodMk_left) n

end DufetelleMath.MathematicalFinance
