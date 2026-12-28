/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedStateUniqueness

/-! Local marked calibration branch and state uniqueness for general analytic perturbations. -/

open Metric Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {Y Ω X E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PointwiseBanachAlgebraData Y Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "U" => (X × A × A)
local notation "P" => (E × U)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (p k : X →L[ℝ] (PointwiseBanachAlgebra D)) (L : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X)
  (B : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X →L[ℝ] X)
  (f : X) (h : E →L[ℝ] (PointwiseBanachAlgebra D))
  (g : E × X × (PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D) → X)
  (m : E × X → (PointwiseBanachAlgebra D))

variable [CompleteSpace Y] {M K N r d δ : ℝ}

variable [CompleteSpace X]

/-- Analytic state and scalar increments. The positive denominator and
the positive square root hold together on the parameter neighborhood.
Uniqueness compares states allowing arbitrary positive auxiliary profiles. -/
def HasCIRPositivePerturbedBranch (r : ℝ) : Prop :=
  ∃ (x : E → X) (v : E → A × A), AnalyticAt ℝ x 0 ∧ AnalyticAt ℝ v 0 ∧
    (∀ᶠ e in 𝓝 (0 : E), ‖(x e,v e)‖ < r ∧
      (∀ t, 0 < 1 + ev t (k (x e) + m (e,x e))) ∧
      IsCIRPositiveMarkedPair D p k (h e) (m (e,x e)) (x e) (v e) ∧
      x e = f + g (e,x e,v e) + L (v e - cirPriceVariation (p (x e) - k (x e))) + B (v e) (x e)) ∧
    (∀ᶠ w in 𝓝 ((0 : E),x 0), IsCIRMarkedFixedState D p k L B f h g m w.1 w.2 → w.2 = x w.1)

theorem hasCIRPositivePerturbedBranch
    (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K) (hB : ‖B‖ ≤ N)
    (hr : IsCIRQuadraticRadius M K N r d δ) (hf : ‖f‖ ≤ δ)
    (hg : ∀ u, AnalyticAt ℝ g (0,u)) (hm : ∀ x, AnalyticAt ℝ m (0,x))
    (hg₀ : ∀ u, g (0,u) = 0) (hm₀ : ∀ x, m (0,x) = 0) :
    HasCIRPositivePerturbedBranch D p k L B f h g m r := by
  let a (v : P) := m (v.1,v.2.1)
  have ha (u : U) : AnalyticAt ℝ a (0,u) := by
    have hc : AnalyticAt ℝ (fun v : P => (v.1,v.2.1)) (0,u) :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    exact (hm u.1).comp (f := fun v : P => (v.1,v.2.1)) hc
  obtain ⟨u,hu,he,hi,_⟩ := exists_analytic_cirPerturbedSystem p k L B f h g a hp hk hL hB
    hr hf hg ha hg₀ (fun v => hm₀ v.1)
  have hz := he.self_of_nhds
  have ha' := cirPerturbedSystem_positive_near_zero D p k L B f h g m hk hr hm hm₀ u hu he
  have uniq := cirMarkedFixedState_unique D p k L B f h g m hp hk hr hm hm₀ u hz.1 hz.2 hi
  refine ⟨fun e => (u e).1,fun e => (u e).2,analyticAt_fst.comp hu,analyticAt_snd.comp hu,?_,uniq⟩
  filter_upwards [he,ha'] with e hem hv
  exact ⟨mem_ball_zero_iff.mp hem.1,hv.2.1,hv.2.2.1,hem.2.1⟩

end DufetelleMath.MathematicalFinance.BanachLSV
