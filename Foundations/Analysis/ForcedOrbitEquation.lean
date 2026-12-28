/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOrbitFamily
import Foundations.Analysis.OrbitEvolutionRestriction

/-! A second evolution driven by a known field through a strongly
measurable family of operators. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] Y)
  (A : Icc (0:ℝ) T → V →L[ℝ] Y) (F : Icc (0:ℝ) T → X →L[ℝ] Y)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "U" => (Lp X 2 τ)
local notation "Z" => (Lp Y 2 τ)

/-- The prescribed field enters with positive sign on the source side. -/
def IsForcedOrbitSolution (f : Z) (u : U) (g : G) : Prop :=
  ∀ᵐ t ∂τ, f t + F (π₀ t) (u t) = g.val.2 t + A (π₀ t) (g.val.1 t)

theorem forcedOrbitSolution_iff (E : G ≃L[ℝ] Z) (he : IsOrbitEvolution hT J A E)
    (L : U →L[ℝ] Z) (hl : ∀ u, L u =ᵐ[τ] fun t => F (π₀ t) (u t))
    (f : Z) (u : U) (g : G) :
    IsForcedOrbitSolution hT J A F f u g ↔ g = E.symm (f + L u) := by
  have hm := he g
  rw [← E.injective.eq_iff,E.apply_symm_apply,Lp.ext_iff]
  apply Filter.eventually_congr
  filter_upwards [hm,Lp.coeFn_add f (L u),hl u] with t ht ht' hu
  rw [ht,ht',Pi.add_apply,hu,eq_comm]

theorem norm_restricted_orbit_le (L : U →L[ℝ] Z)
    (hl : ∀ u, L u =ᵐ[τ] fun t => F (π₀ t) (u t)) {C : ℝ} (hc : ∀ t, ‖F t‖ ≤ C)
    {r : ℝ} (hr : r ≤ T) (u : U) :
    ‖initialIntervalLpRestriction Y hr (L u)‖ ≤ C * ‖initialIntervalLpRestriction X hr u‖ := by
  have hm : volume.restrict (Ioc 0 r) ≤ τ := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hr)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [initialIntervalLpRestriction_ae hr (L u),initialIntervalLpRestriction_ae hr u,
    ae_mono hm (hl u)] with t ht hu he
  rw [ht,hu,he]
  exact (F (π₀ t)).le_of_opNorm_le (hc _) (u t)

end DufetelleMath.Analysis
