/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DensePivotWeakEvolution
import Foundations.Analysis.BoundedFormClassGardingInverse

/-! A reference evolution with the Riesz form on the energy space. -/

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [SeparableSpace V] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)

/-- The constant Riesz form gives a coercive reference evolution for any injective
Hilbert pivot. The diagonal identity holds simultaneously for every energy vector. -/
theorem exists_rieszPivotReference [CompleteSpace H] (hT : 0 ≤ T)
    (S : V →L[ℝ] H) (hS : Function.Injective S) :
    ∃ (a : A) (E : zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 ≃L[ℝ] Lp Y 2 τ),
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a ∧
      ∀ᵐ t ∂τ, ∀ u : V, a t u u = ‖u‖^2 := by
  let J := hilbertPivotMass S
  have hJ (u : V) (hu : u ≠ 0) : 0 < J u u := by
    have hSu : S u ≠ 0 := fun h => hu (hS (h.trans (map_zero S).symm))
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hSu)).trans_eq
      (real_inner_self_eq_norm_sq (S u)).symm
  have hSym (u v : V) : J u v = J v u := real_inner_comm (S v) (S u)
  let R : V →L[ℝ] Y := innerSL ℝ
  let P := ContinuousMap.const (Icc (0 : ℝ) T) R
  let a : A := Lp.const ⊤ τ R
  have he : a =ᵐ[τ] fun t => P (projIcc 0 T hT t) := Lp.coeFn_const ⊤ τ R
  have hR (t : Icc (0 : ℝ) T) (u : V) : P t u u = ‖u‖^2 :=
    real_inner_self_eq_norm_sq u
  have hG (t : Icc (0 : ℝ) T) (u : V) : 1 * ‖u‖^2 ≤ P t u u + 0 / 2 * J u u := by
    rw [hR, one_mul, zero_div, zero_mul, add_zero]
  obtain ⟨E, hE, _⟩ := exists_zeroTraceEvolutionClassEquiv_of_continuous_garding
    hT J hJ hSym P a he (κ := 1) (k := 0) zero_lt_one le_rfl hG
  refine ⟨a, E, hE, ?_⟩
  filter_upwards [he] with t ht
  intro u
  rw [ht, hR]

end DufetelleMath.Analysis
