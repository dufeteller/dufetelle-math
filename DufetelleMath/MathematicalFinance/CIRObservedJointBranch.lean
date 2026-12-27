/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInteriorPrices
import DufetelleMath.MathematicalFinance.CIRObservedInteriorBranch

/-! Identified marginals on the open ball of observed perturbations. -/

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
def HasObservedJointBranch (law : X → I → Measure (ℝ × ℝ)) (Q : ℝ → ℝ → ℝ) (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) : Prop :=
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
    let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
    let w := fun h => D.eval (g h).1
    let v := fun h => D.eval (g h).2
    let cl := clampTimeInterval hT
    ∃ R : E → Measure C(I,ℝ × ℝ), ∀ y ∈ ball (0 : E) ε,
      IsCIRRealizedPath hν hr hT ξ a₀ Q q c r incl
        (fun t x => w y (t,x)) (fun t x => v y (t,x)) (R y) ∧
      HasCIRPathPriceAdjoint hν hr hT ξ a₀ Q q c r incl w v R y ∧
      IsCIRInteriorLaw hT ξ ν rate (fun t x => a₀*(1+w y (cl t,x)))
        (fun t x => c (incl (cl t)) x*(1+v y (cl t,x))) (R y) ∧
      ∀ t : I, (R y).map (fun z => z t) = law (u y) t

theorem HasObservedInteriorBranch.joint (law : X → I → Measure (ℝ × ℝ)) (Q : ℝ → ℝ → ℝ)
    (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ)
    (hmatch : letI := δ.1; letI := δ.2
      ∀ (h : E) (x : X), Good h x → ∀ v : Z × Z,
      MatchesCIRObservedIncrements D p a b (m h) x v →
      ∀ P : Measure C(I,ℝ × ℝ), IsCIRRealizedPath hν hr hT ξ a₀ Q q c r incl
        (fun t z => D.eval v.1 (t,z)) (fun t z => D.eval v.2 (t,z)) P →
      ∀ t : I, P.map (fun z => z t) = law x t)
    (h : HasObservedInteriorBranch hν hr hT ξ j σ δ D p a b m ε Good Q tol a₀ q c r incl) :
    HasObservedJointBranch hν hr hT ξ j σ δ D p a b m ε Good law Q tol a₀ q c r incl := by
  let _ := δ.1
  let _ := δ.2
  refine h.elim fun u hu => hu.elim fun g hg =>
    ⟨u,g,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,?_⟩
  refine hg.2.2.2.2.elim fun R hR => ⟨R,fun y hy => ?_⟩
  have he := hR y hy
  have hm := hg.2.2.1 y (ball_subset_closedBall hy)
  exact ⟨he.1,he.2.1,he.2.2,hmatch y (u y) hm.1 (g y) hm.2.2 (R y) he.1⟩

end DufetelleMath.MathematicalFinance
