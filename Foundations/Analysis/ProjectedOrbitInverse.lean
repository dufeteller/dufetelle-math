/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CompactPathInverse
import Foundations.Analysis.ForcedOrbitInverse

/-! Solve a projected equation first, then the full equation forced
by that solution. Both estimates hold on all initial intervals. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V Y W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] Y) (K : W →L[ℝ] Z)
  (A : Icc (0:ℝ) T → V →L[ℝ] Y) (B : Icc (0:ℝ) T → W →L[ℝ] Z)
  (R : Icc (0:ℝ) T → Y →L[ℝ] Z) (F : Icc (0:ℝ) T → W →L[ℝ] Y)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "H" => zeroTraceTimeGraph (μ := τ) K 0
local notation "P" => Lp Y 2 τ
local notation "Q" => Lp Z 2 τ
local notation "X" => Lp W 2 τ

/-- The auxiliary graph solves the projected load, with no external
information on its value. -/
def IsProjectedOrbitSolution (f : P) (u : G) : Prop :=
  ∃ w : H, (∀ᵐ t ∂τ, R (π₀ t) (f t) = w.val.2 t + B (π₀ t) (w.val.1 t)) ∧
    IsForcedOrbitSolution hT J A F f w.val.1 u

def HasCausalGraphInverse
    (Sol : (P : Type _) → (G : Type _) → Prop) (a : ℝ) : Prop :=
  ∃ L : P →L[ℝ] G,
    (∀ f u, Sol f u ↔ u = L f) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f : P),
      ‖zeroTraceInitialIntervalRestriction htT J (L f)‖ ≤ a*‖initialIntervalLpRestriction Y htT f‖) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f g : P),
      initialIntervalLpRestriction Y htT f = initialIntervalLpRestriction Y htT g →
        zeroTraceInitialIntervalRestriction htT J (L f) = zeroTraceInitialIntervalRestriction htT J (L g))

theorem exists_projectedOrbitInverse {a b c d : ℝ}
    (hB : HasUniformOrbitInverse hT K B b) (hA : HasForcedOrbitInverse hT J A F a d)
    (hr : Continuous R) (hC : ∀ t, ‖R t‖ ≤ c) :
    HasCausalGraphInverse J (IsProjectedOrbitSolution hT J K A B R F)
      (|a| * (1 + |d| * (|b| * c))) := by
  obtain ⟨E,he,hb⟩ := hB
  obtain ⟨D,hd,hn,_⟩ := hA
  let L := compactTimeAction hT R hr
  let M := E.symm.toContinuousLinearMap.comp L
  let proj := (ContinuousLinearMap.fst ℝ X Q).comp (H).subtypeL
  let U := D.comp ((ContinuousLinearMap.id ℝ P).prod (proj.comp M))
  have hm (f : P) (w : H) :
      (∀ᵐ t ∂τ, R (π₀ t) (f t) = w.val.2 t + B (π₀ t) (w.val.1 t)) ↔ w = M f := by
    have hl := compactTimeAction_ae hT R hr f
    change _ ↔ w = E.symm (L f)
    rw [E.eq_symm_apply,Lp.ext_iff]
    exact ⟨fun h => ((he w).trans (Filter.EventuallyEq.symm h)).trans hl.symm,
      fun h => (hl.symm.trans h.symm).trans (he w)⟩
  have hu {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (f : P) :
      ‖zeroTraceInitialIntervalRestriction htT J (U f)‖ ≤
        |a| * (1 + |d| * (|b| * c)) * ‖initialIntervalLpRestriction Y htT f‖ := by
    have hv : ‖initialIntervalLpRestriction W htT (M f).val.1‖ ≤
        |b| * c * ‖initialIntervalLpRestriction Y htT f‖ := by
      refine (norm_fst_le (zeroTraceInitialIntervalRestriction htT K (M f)).val).trans ?_
      refine (hb ht htT (L f)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) (norm_restricted_orbit_le hT R L
        (compactTimeAction_ae hT R hr) hC htT f) (norm_nonneg _) (abs_nonneg _)
    refine (hn ht htT f (M f).val.1).trans ?_
    rw [mul_assoc (|a|) (1+_),add_mul,one_mul,mul_assoc (|d|)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul (le_abs_self d) hv (norm_nonneg _) (abs_nonneg _))) (abs_nonneg _)
  refine ⟨U,?_,@hu,?_⟩
  · intro f u
    constructor
    · rintro ⟨w,hw,hu'⟩
      have hw' := (hm f w).mp hw
      subst w
      exact (hd _ _ _).mp hu'
    · intro h
      exact ⟨M f,(hm f _).mpr rfl,(hd _ _ _).mpr h⟩
  · intro t ht htT f g h
    have hv := hu ht htT (f-g)
    rw [map_sub,map_sub,map_sub,h,sub_self,norm_zero,mul_zero] at hv
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)

end DufetelleMath.Analysis
