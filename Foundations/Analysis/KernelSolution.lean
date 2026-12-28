/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrbitEvolutionRestriction

/-! Removing an extension from an evolution on an invariant kernel. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] V →L[ℝ] ℝ)
  (W : Submodule ℝ V) (Q : V →L[ℝ] W)
  (D : Icc (0:ℝ) T → V →L[ℝ] V) (A U : Icc (0:ℝ) T → V →L[ℝ] V →L[ℝ] ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "Y" => Lp (V →L[ℝ] ℝ) 2 τ

theorem kernelSolution_iff (E : G ≃L[ℝ] Y) (he : IsOrbitEvolution hT J A E)
    (hu : ∀ t u, Q (D t u) = 0 → A t u = U t u)
    (f : Y) (g : G) (hg : ∀ᵐ t ∂τ, Q (D (π₀ t) (g.val.1 t)) = 0) :
    ((∀ᵐ t ∂τ, Q (D (π₀ t) (g.val.1 t)) = 0) ∧
      f =ᵐ[τ] fun t => g.val.2 t + U (π₀ t) (g.val.1 t)) ↔ E g = f := by
  have heq : E g =ᵐ[τ] fun t => g.val.2 t + U (π₀ t) (g.val.1 t) := by
    refine (he g).trans ?_
    filter_upwards [hg] with t ht
    rw [hu _ _ ht]
  constructor
  · intro h
    exact Lp.ext (heq.trans h.2.symm)
  · intro h
    rw [h] at heq
    exact ⟨hg,heq⟩

theorem kernelSolution_of_load
    (E : G ≃L[ℝ] Y) (he : IsOrbitEvolution hT J A E)
    (hu : ∀ t u, Q (D t u) = 0 → A t u = U t u)
    (hc : ∀ g : G, (∀ᵐ t ∂τ, ∀ v : W,
      (g.val.2 t + A (π₀ t) (g.val.1 t)) (D (π₀ t) v.val) = 0) →
      ∀ᵐ t ∂τ, Q (D (π₀ t) (g.val.1 t)) = 0)
    (f : Y) (hf : ∀ᵐ t ∂τ, ∀ v : W, f t (D (π₀ t) v.val) = 0) :
    (∀ᵐ t ∂τ, Q (D (π₀ t) ((E.symm f).val.1 t)) = 0) ∧
      f =ᵐ[τ] fun t => (E.symm f).val.2 t + U (π₀ t) ((E.symm f).val.1 t) := by
  have eq := he (E.symm f)
  rw [E.apply_symm_apply] at eq
  have hz : ∀ᵐ t ∂τ, Q (D (π₀ t) ((E.symm f).val.1 t)) = 0 := by
    apply hc (E.symm f)
    filter_upwards [eq,hf] with t ht h
    rw [← ht]
    exact h
  exact (kernelSolution_iff hT J W Q D A U E he hu f _ hz).mpr (E.apply_symm_apply _)

end DufetelleMath.Analysis
