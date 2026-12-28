/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerTimePath
import Foundations.Analysis.InitialIntervalClassEvolution

/-! Passing compact continuous coefficient paths to shorter initial intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] {t T : ℝ}

/-- The clamped full and short representatives agree almost everywhere
on the short interval for a path and its continuous restriction. -/
theorem boundedBochnerTimePath_ae_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (f : C(Icc (0 : ℝ) T,X)) :
    let inl : C(Icc (0 : ℝ) t,Icc (0 : ℝ) T) := ⟨fun s => ⟨s,s.prop.1,s.prop.2.trans htT⟩,
      continuous_subtype_val.subtype_mk _⟩
    boundedBochnerTimePath (ht.trans htT) f =ᵐ[volume.restrict (Ioc 0 t)]
      boundedBochnerTimePath ht (f.comp inl) := by
  intro inl
  let ν := volume.restrict (Ioc (0 : ℝ) t)
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have hμ : ν ≤ μ := Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl
  filter_upwards [ae_mono hμ (boundedBochnerTimePath_ae (ht.trans htT) f),
    boundedBochnerTimePath_ae ht (f.comp inl),ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h₀ h₁ hs
  have hst : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le,hs.2⟩
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hst.1,hst.2.trans htT⟩
  rw [h₀,h₁,projIcc_of_mem _ hst,projIcc_of_mem _ hsT]
  rfl

end DufetelleMath.Analysis
