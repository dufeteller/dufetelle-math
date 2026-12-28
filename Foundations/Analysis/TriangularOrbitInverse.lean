/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedOrbitInverse

/-! Composition of a first solution operator with a second equation
forced by its state. Both graph coordinates inherit causality. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {T : ℝ} (hT : 0 ≤ T)
  (J : V →L[ℝ] V →L[ℝ] ℝ) (K : U →L[ℝ] U →L[ℝ] ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "H" => zeroTraceTimeGraph (μ := τ) K 0
local notation "X" => (Lp V 2 τ)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Z" => (U →L[ℝ] ℝ)
local notation "P" => (Lp Y 2 τ)
local notation "Q" => (Lp Z 2 τ)

variable (A : Icc (0:ℝ) T → U →L[ℝ] U →L[ℝ] ℝ)
  (F : Icc (0:ℝ) T → V →L[ℝ] U →L[ℝ] ℝ)
  (Src : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) → Prop)
  (Sol : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) → (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0 : Type _) → Prop)
  (Compat : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) → Lp (U →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) → Prop)
  (Match : (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0 : Type _) → (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) K 0 : Type _) → Prop)

/-- The map is on the full product. The equations and compatibility
of its two outputs hold on the prescribed source class. -/
def HasTriangularOrbitInverse (a b c : ℝ) : Prop :=
  ∃ R : P × Q →L[ℝ] ((G : Type _) × (H : Type _)),
    (∀ f g, Src f → Compat f g →
      let u := (R (f,g)).1
      let v := (R (f,g)).2
      Sol f u ∧ IsForcedOrbitSolution hT K A F g u.val.1 v ∧ Match u v ∧
        ∀ x y, Sol f x → IsForcedOrbitSolution hT K A F g x.val.1 y → (x,y) = R (f,g)) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f : P) (g : Q),
      let n := ‖initialIntervalLpRestriction Y htT f‖
      ‖zeroTraceInitialIntervalRestriction htT J (R (f,g)).1‖ ≤ a*n ∧
      ‖zeroTraceInitialIntervalRestriction htT K (R (f,g)).2‖ ≤
        |b| * (‖initialIntervalLpRestriction Z htT g‖ + |c| * (a*n))) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f f' : P) (g g' : Q),
      initialIntervalLpRestriction Y htT f = initialIntervalLpRestriction Y htT f' →
      initialIntervalLpRestriction Z htT g = initialIntervalLpRestriction Z htT g' →
      zeroTraceInitialIntervalRestriction htT J (R (f,g)).1 =
        zeroTraceInitialIntervalRestriction htT J (R (f',g')).1 ∧
      zeroTraceInitialIntervalRestriction htT K (R (f,g)).2 =
        zeroTraceInitialIntervalRestriction htT K (R (f',g')).2)

theorem exists_triangularOrbitInverse {a b c : ℝ}
    (L : P →L[ℝ] G)
    (hs : ∀ f, Src f → Sol f (L f) ∧ ∀ u, Sol f u → u = L f)
    (hb : ∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f : P),
      ‖zeroTraceInitialIntervalRestriction htT J (L f)‖ ≤ a*‖initialIntervalLpRestriction Y htT f‖)
    (hc : ∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f g : P),
      initialIntervalLpRestriction Y htT f = initialIntervalLpRestriction Y htT g →
        zeroTraceInitialIntervalRestriction htT J (L f) = zeroTraceInitialIntervalRestriction htT J (L g))
    (hf : HasForcedOrbitInverse hT K A F b c)
    (hm : ∀ f g u v, Compat f g → Sol f u → IsForcedOrbitSolution hT K A F g u.val.1 v → Match u v) :
    HasTriangularOrbitInverse hT J K A F Src Sol Compat Match a b c := by
  obtain ⟨D,hd,hN,hD⟩ := hf
  let proj := (ContinuousLinearMap.fst ℝ X P).comp (G).subtypeL
  let L₀ := L.comp (ContinuousLinearMap.fst ℝ P Q)
  let L₁ := D.comp ((ContinuousLinearMap.snd ℝ P Q).prod (proj.comp L₀))
  refine ⟨L₀.prod L₁,?_,?_,?_⟩
  · intro f g hsrc hcomp
    have hu := (hs f hsrc).1
    have hv := (hd g (L f).val.1 _).mpr rfl
    refine ⟨hu,hv,hm f g _ _ hcomp hu hv,?_⟩
    intro x y hx hy
    have ex := (hs f hsrc).2 x hx
    subst x
    exact Prod.ext rfl ((hd _ _ _).mp hy)
  · intro t ht htT f g
    have h₀ := hb ht htT f
    have h₁ := hN ht htT g (L f).val.1
    have hu : ‖initialIntervalLpRestriction V htT (L f).val.1‖ ≤
        a * ‖initialIntervalLpRestriction Y htT f‖ :=
      (norm_fst_le (zeroTraceInitialIntervalRestriction htT J (L f)).val).trans h₀
    exact ⟨h₀,h₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul (le_abs_self c) hu (norm_nonneg _) (abs_nonneg _))) (abs_nonneg _))⟩
  · intro t ht htT f f' g g' hfl hgh
    have h₀ := hc ht htT f f' hfl
    have hu := congrArg (fun z => z.val.1) h₀
    exact ⟨h₀,hD ht htT g g' (L f).val.1 (L f').val.1 hgh hu⟩

end DufetelleMath.Analysis
