/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DeterministicItoGaussianReserves

/-! Independent Gaussian reserves for deterministic Itô paths. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace DufetelleMath.MathematicalFinance

open LSV

/-- A deterministic-integrand Itô family has a standard terminal reserve
independent of all projected paths. Its projection coefficients are the
ordinary integrals of the products of the corresponding integrands. -/
theorem exists_deterministic_Ito_terminal_reserve
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (f : E → Icc (0 : ℝ) d.T → ℝ) (hf : ∀ e, Measurable (f e))
    (C : E → ℝ) (hC : ∀ e, 0 ≤ C e) (hBound : ∀ e t, |f e t| ≤ C e) (r : E)
    (hA : 0 < ∫ s in Ioc (0 : ℝ) d.T, (f r (scalarTimeClamp d.T hT.le s))^2) :
    let I := Icc (0 : ℝ) d.T
    let F := fun (e : E) s => f e (scalarTimeClamp d.T hT.le s)
    let B := fun (e : E) (t : I) => ∫ s in Ioc (0 : ℝ) t.val,F e s*F r s
    let A := ∫ s in Ioc (0 : ℝ) d.T,(F r s)^2
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    ∃ (J : E → I → Ω → ℝ) (Z : Ω → ℝ) (R : Ω → E → C(I,ℝ)),
      (∀ e, Martingale (J e) ℱ μ ∧ (∀ᵐ ω ∂μ, Continuous (J e · ω)) ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => F e s) (J e)) ∧
      IsGaussianProcess (fun i : E × I => J i.1 i.2) μ ∧
      (∀ ω, Z ω = J r tT ω/Real.sqrt A) ∧
      μ.map Z = gaussianReal 0 1 ∧ Measurable R ∧ IndepFun Z R μ ∧
      ∀ e, ∀ᵐ ω ∂μ, ∀ t, J e t ω = R ω e t+B e t/Real.sqrt A*Z ω := by
  intro I F B A tT
  obtain ⟨J,Z,R,hJI,hG,hZ,hLaw,hmR,hInd,hRep⟩ := exists_deterministic_Ito_orthogonal_reserves
    d hT μ ℱ W hW hQ hWg hWc f hf C hC hBound (K := Unit) (fun _ => r) (fun _ => hA)
    (fun j k hj => (hj (Subsingleton.elim j k)).elim)
  have hZm (k : Unit) : Measurable (fun ω => Z ω k) := by
    simp_rw [hZ]
    exact ((((hJI r).1.stronglyMeasurable tT).mono (ℱ.le tT)).measurable).div_const _
  have hEval := measurePreserving_eval (μ := fun (_ : Unit) => gaussianReal 0 1) ()
  refine ⟨J,fun ω => Z ω (),R,hJI,hG,fun ω => hZ ω (),?_,hmR,
    hInd.comp (measurable_pi_apply ()) measurable_id,?_⟩
  · change μ.map ((Function.eval ()) ∘ Z) = gaussianReal 0 1
    rw [← Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval hZm),hLaw,hEval.map_eq]
  · intro e
    filter_upwards [hRep e] with ω hω t
    simpa only [Fintype.sum_unique] using hω t

end DufetelleMath.MathematicalFinance
