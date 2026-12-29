/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrbitUniqueness

/-! Continuity for a moving input under a uniformly bounded family,
and comparison at a common forcing. -/
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

theorem continuous_orbit_action {E F ι : Type*} [TopologicalSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ι → E →L[ℝ] F) {k : ℝ} (ha : ∀ t, ‖A t‖ ≤ k)
    (hc : ∀ u, Continuous (fun t => A t u)) {u : ι → E} (hu : Continuous u) :
    Continuous (fun t => A t (u t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have he : Tendsto (fun s => A s (u s - u t)) (𝓝 t) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => (A s).le_of_opNorm_le (ha s) (u s - u t)) ?_
    simpa only [sub_self,norm_zero,mul_zero] using
      (((hu.tendsto t).sub (tendsto_const_nhds (x := u t))).norm.const_mul k)
  have hc' := he.add ((hc (u t)).tendsto t)
  change Tendsto (fun s => A s (u s)) (𝓝 t) (𝓝 (A t (u t)))
  simpa only [map_sub,sub_add_cancel,zero_add] using hc'

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} (S : V →L[ℝ] H)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "Y" => (V →L[ℝ] ℝ)

theorem forcedOrbit_unique_of_common_load (hT : 0 ≤ T)
    (A F : Icc (0:ℝ) T → V →L[ℝ] Y) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c)
    (ha : ∀ t u, c * ‖u‖^2 ≤ A t u u + k * ‖S u‖^2)
    (f : Lp Y 2 τ) (x : Lp V 2 τ) (u g : G)
    (hu : IsForcedOrbitSolution hT J A F f x u)
    (hg : IsForcedOrbitSolution hT J A F f x g) : g = u := by
  apply zeroTrace_orbit_unique S (fun t => A (projIcc 0 T hT t)) hk hc
    (fun t => ha _) g u
  filter_upwards [hg,hu] with t ht hu'
  exact ht.symm.trans hu'

end DufetelleMath.Analysis
