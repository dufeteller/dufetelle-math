/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientDerivative

/-! Finite price jets imply smooth physical coefficient orbits. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A finite compatible coefficient jet with uniform Lipschitz bounds on
its derivatives gives a bounded Bochner translation orbit of the same order. -/
theorem contDiff_cirBochnerPriceShiftCoefficient_of_profileJet {α : Type*} [MeasurableSpace α]
    (τ : Measure α) {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    (u : ℕ → Lp (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) ⊤ τ) (n : ℕ)
    (f : ℕ → α → ℝ × ℝ → ℝ) (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (h : ∀ i ≤ n, ∀ᵐ t ∂τ, (u i t =ᵐ[cirEnergyMeasure ν rate j heavy] f i t) ∧
      (u (i+1) t =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => deriv (fun x => f i t (x,z.2)) z.1) ∧
      (∀ y, Differentiable ℝ (fun x => f i t (x,y))) ∧
      (∀ x y z, ‖deriv (fun s => f i t (s,z)) x-deriv (fun s => f i t (s,z)) y‖ ≤ K i*|x-y|)) :
    ContDiff ℝ n (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u 0)) ∧
      ∀ k ≤ n, iteratedDeriv k (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u 0)) =
        fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u k) :=
  contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain hν hr j heavy τ u n fun k hk =>
    hasDerivAt_cirBochnerPriceShiftCoefficient_zero hν hr j heavy τ (u k) (u (k+1)) (f k) (hK k) (h k hk)

end DufetelleMath.MathematicalFinance
