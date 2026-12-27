/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotContinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Lift a strong time trace into a closed energy subspace. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}

/-- Almost-everywhere membership of a continuous path in a closed subspace extends
throughout its interval, including a degenerate interval with prescribed initial membership. -/
theorem continuousTimePath_mem_closedSubmodule_of_ae (hT : 0 ≤ T) (K : Submodule ℝ E)
    (hK : IsClosed (K : Set E)) (u : C(Icc (0 : ℝ) T,E)) (h₀ : u ⟨0,le_rfl,hT⟩ ∈ K)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u (clampTimeInterval hT t) ∈ K) :
    ∀ t : Icc (0 : ℝ) T, u t ∈ K := by
  intro t
  rcases hT.eq_or_lt with he | hp
  · have ht : t = ⟨0,le_rfl,hT⟩ := Subtype.ext (le_antisymm (t.property.2.trans he.ge) t.property.1)
    exact ht.symm ▸ h₀
  let d (s : ℝ) := Metric.infDist (u (clampTimeInterval hT s)) (K : Set E)
  have hd : Continuous d := (Metric.continuous_infDist_pt _).comp (u.continuous.comp (clampTimeInterval hT).continuous)
  have hD : d =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact h.mono fun _ hs => Metric.infDist_zero_of_mem hs
  have hEq := (Measure.eqOn_Ioo_of_ae_eq volume hD hd.continuousOn continuous_const.continuousOn).closure
    hd (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  rw [closure_Ioo hp.ne] at hEq
  have hdt : Metric.infDist (u t) (K : Set E) = 0 := by
    have heq := hEq t.property
    change Metric.infDist (u (clampTimeInterval hT t)) (K : Set E) = 0 at heq
    simpa only [clampTimeInterval_apply_of_mem hT t.property,Subtype.coe_eta] using heq
  exact (hK.mem_iff_infDist_zero ⟨0,K.zero_mem⟩).mpr hdt

/-- The path lift keeps exactly the original strong time trace norm. -/
noncomputable def continuousTimePath_closedSubmoduleLift (hT : 0 ≤ T) (K : Submodule ℝ E)
    (hK : IsClosed (K : Set E)) (u : C(Icc (0 : ℝ) T,E)) (h₀ : u ⟨0,le_rfl,hT⟩ ∈ K)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u (clampTimeInterval hT t) ∈ K) : C(Icc (0 : ℝ) T,K) :=
  ⟨fun t => ⟨u t,continuousTimePath_mem_closedSubmodule_of_ae hT K hK u h₀ h t⟩,
    u.continuous.subtype_mk _⟩

theorem norm_continuousTimePath_closedSubmoduleLift (hT : 0 ≤ T) (K : Submodule ℝ E)
    (hK : IsClosed (K : Set E)) (u : C(Icc (0 : ℝ) T,E)) (h₀ : u ⟨0,le_rfl,hT⟩ ∈ K)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u (clampTimeInterval hT t) ∈ K) :
    ‖continuousTimePath_closedSubmoduleLift hT K hK u h₀ h‖ = ‖u‖ := by
  let v := continuousTimePath_closedSubmoduleLift hT K hK u h₀ h
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t => ContinuousMap.norm_coe_le_norm u t
  · exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun t => ContinuousMap.norm_coe_le_norm v t

end DufetelleMath.Analysis
