/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalGraphRestriction

/-! Initial-interval compatibility from almost-everywhere evaluation
of the forms on the actual states. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T t : ℝ}

local notation "m[" u "]" => volume.restrict (Ioc (0:ℝ) u)

/-- A graph equivalence realizes the specified form on the interval.
This uses no Bochner norm on the space of form-valued paths. -/
def IsOrbitEvolution (hT : 0 ≤ T) (J : V →L[ℝ] W)
    (A : Icc (0:ℝ) T → V →L[ℝ] W)
    (E : zeroTraceTimeGraph (μ := m[T]) J 0 ≃L[ℝ] Lp W 2 m[T]) : Prop :=
  ∀ U, E U =ᵐ[m[T]] fun x => U.val.2 x + A (projIcc 0 T hT x) (U.val.1 x)

theorem orbitEvolution_inverse_restriction (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (J : V →L[ℝ] W) (A : Icc (0:ℝ) T → V →L[ℝ] W) (B : Icc (0:ℝ) t → V →L[ℝ] W)
    (E : zeroTraceTimeGraph (μ := m[T]) J 0 ≃L[ℝ] Lp W 2 m[T])
    (D : zeroTraceTimeGraph (μ := m[t]) J 0 ≃L[ℝ] Lp W 2 m[t])
    (he : IsOrbitEvolution hT J A E) (hd : IsOrbitEvolution ht J B D)
    (hab : ∀ x : Icc (0:ℝ) t, A ⟨x.1,x.2.1,x.2.2.trans htT⟩ = B x)
    (f : Lp W 2 m[T]) :
    zeroTraceInitialIntervalRestriction htT J (E.symm f) =
      D.symm (initialIntervalLpRestriction W htT f) := by
  let u := E.symm f
  let r := zeroTraceInitialIntervalRestriction htT J u
  have hm : m[t] ≤ m[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  apply D.injective
  rw [D.apply_symm_apply]
  change D r = initialIntervalLpRestriction W htT f
  have hu : E u = f := E.apply_symm_apply _
  have hf := he u
  rw [hu] at hf
  apply Lp.ext
  filter_upwards [initialIntervalLpRestriction_ae htT f,ae_mono hm hf,hd r,
    initialIntervalLpRestriction_ae htT u.val.1,initialIntervalLpRestriction_ae htT u.val.2,
    ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) t) measurableSet_Ioc]
    with x hfx hu₀ hr hv hw hx
  rw [hfx,hu₀,hr]
  change initialIntervalLpRestriction W htT u.val.2 x +
    B (projIcc 0 t ht x) (initialIntervalLpRestriction V htT u.val.1 x) =
    u.val.2 x + A (projIcc 0 T hT x) (u.val.1 x)
  have hy : x ∈ Icc (0:ℝ) t := ⟨hx.1.le,hx.2⟩
  have hz : x ∈ Icc (0:ℝ) T := ⟨hy.1,hy.2.trans htT⟩
  rw [hw,hv,projIcc_of_mem ht hy,projIcc_of_mem hT hz,hab ⟨x,hy⟩]

end DufetelleMath.Analysis
