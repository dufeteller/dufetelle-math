/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandPriceAdjoint
import DufetelleMath.MathematicalFinance.CIRObservedIncrementBranch

/-! Apply the band adjoint to the identified pair on an analytic state branch. -/

open MeasureTheory Set Metric
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

variable {X Z I ι κ : Type} {W : ι → Type} [MeasurableSpace I]
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z (I × ℝ) δ.1 δ.2)
    (p : ∀ j, I → κ → Z → W j) (a b : ∀ j, I → κ → X → W j)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → I × ℝ → ℝ)
    (ε : ℝ) (Good : E → X → Prop)

def HasCIRAlgebraFrozenData (μ : Measure (ℝ × ℝ)) : Prop :=
  letI := δ.1
  letI := δ.2
  ∀ θ : ℝ → I, Measurable θ → HasCIRScalarFrozenData μ
    (fun z => D.eval z) (fun z v => deriv (fun x => D.eval z (v.1,x)) v.2) K θ

/-- The same increments serve for every finite selection of marked
dates and every bounded signed payoff on the pivot. -/
def HasObservedMarkedBranch (tol a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (u : E → X) (g : E → Z × Z), AnalyticOnNhd ℝ u (ball 0 ε) ∧
    AnalyticOnNhd ℝ g (ball 0 ε) ∧
    (∀ w ∈ closedBall (0 : E) ε, Good w (u w) ∧ ‖g w‖ < tol ∧
      MatchesCIRObservedIncrements D p a b (m w) (u w) (g w)) ∧
    ∀ y ∈ ball (0 : E) ε, HasCIRBandPriceAdjoint hν hr ξ j a₀ q c r incl
      (fun h => D.eval (g h).1)
      (fun h v => deriv (fun x => D.eval (g h).1 (v.1,x)) v.2)
      (fun h => D.eval (g h).2) y

theorem HasObservedIncrementBranch.marked
    (a₀ : ℝ) (q c r : Θ → ℝ → ℝ) (incl : I → Θ) (η : ℝ)
    {Q C N k β : ℝ}
    (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j a₀ q c r Q C N k β)
    (htol : IsCIRLightTolerance hν hr ξ j a₀ Q C k η)
    (hf : HasCIRAlgebraFrozenData δ D μe)
    (h : HasObservedIncrementBranch σ δ D p a b m ε Good (cirIncrementJetTolerance η)) :
    HasObservedMarkedBranch hν hr ξ j σ δ D p a b m ε Good
      (cirIncrementJetTolerance η) a₀ q c r incl := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨u,g,hu,hg,hs⟩ := h
  refine ⟨u,g,hu,hg,hs,fun y hy => ?_⟩
  exact hasCIRBandPriceAdjoint_of_scalar hν hr ξ j hk hβ href htol hi
    (fun z => D.eval z) (fun z v => deriv (fun x => D.eval z (v.1,x)) v.2)
    hf g (hg y hy) (hs y (ball_subset_closedBall hy)).2.1.le

end DufetelleMath.MathematicalFinance
