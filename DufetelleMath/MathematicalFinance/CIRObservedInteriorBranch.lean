/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInteriorPrices
import DufetelleMath.MathematicalFinance.CIRObservedExpectedBranch

/-! Interior martingale laws and signed prices on the open ball of observed perturbations. -/

open MeasureTheory Set Metric
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "Θ" => Icc (0 : ℝ) T₀

local notation "I" => Icc (0 : ℝ) T

variable {X Z ι κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z ((Icc (0 : ℝ) T) × ℝ) δ.1 δ.2)
    (p : ∀ j, (Icc (0 : ℝ) T) → κ → Z → W j) (a b : ∀ j, (Icc (0 : ℝ) T) → κ → X → W j)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → (Icc (0 : ℝ) T) × ℝ → ℝ)
    (ε : ℝ) (Good : E → X → Prop)

/-- All signed price adjoints and path laws use the analytic increments
read from the solution of the physical equation. -/
def HasObservedInteriorBranch (Q : ℝ → ℝ → ℝ) (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (u : E → X) (g : E → Z × Z), AnalyticOnNhd ℝ u (ball 0 ε) ∧
    AnalyticOnNhd ℝ g (ball 0 ε) ∧
    (∀ w ∈ closedBall (0 : E) ε, Good w (u w) ∧ ‖g w‖ < tol ∧
      MatchesCIRObservedIncrements D p a b (m w) (u w) (g w)) ∧
    (∀ y ∈ ball (0 : E) ε, (HasCIRBandPriceAdjoint hν hr ξ j a₀ q c r incl
      (fun h => D.eval (g h).1)
      (fun h v => deriv (fun x => D.eval (g h).1 (v.1,x)) v.2)
      (fun h => D.eval (g h).2) y) ∧
      HasCIRPathOperators hν hr hT ξ a₀ Q q c r incl
        (fun t x => D.eval (g y).1 (t,x)) (fun t x => D.eval (g y).2 (t,x))) ∧
    HasCIRInteriorPrices hν hr hT ξ a₀ Q q c r incl
      (fun h => D.eval (g h).1) (fun h => D.eval (g h).2) ε

theorem HasObservedExpectedBranch.interior (Q : ℝ → ℝ → ℝ) (tol a₀ : ℝ)
    (q c r : Θ → ℝ → ℝ) (incl : I → Θ)
    (hc : IsCIRBoundedSlice (fun z : I × ℝ => c (incl z.1) z.2))
    (hb : letI := δ.1; letI := δ.2; ∀ z, IsCIRBoundedSlice (D.eval z))
    (h : HasObservedExpectedBranch hν hr hT ξ j σ δ D p a b m ε Good Q tol a₀ q c r incl) :
    HasObservedInteriorBranch hν hr hT ξ j σ δ D p a b m ε Good Q tol a₀ q c r incl := by
  let _ := δ.1
  let _ := δ.2
  refine h.elim fun u hu => hu.elim fun g hg =>
    ⟨u,g,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_⟩
  exact HasCIRExpectedPrices.interior hν hr hT ξ hc
    (fun y => hb (g y).1) (fun y => hb (g y).2) hg.2.2.2.2

end DufetelleMath.MathematicalFinance
