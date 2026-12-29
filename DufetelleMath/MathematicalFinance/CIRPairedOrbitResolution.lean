/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrbitControl
import DufetelleMath.MathematicalFinance.CIRPhysicalJetResolutionOfEquivs

/-! A pair of physical time equations from two diagonal equivalences
and three flux actions. The statement specifies every map almost
everywhere, even away from the solution. -/
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {V W X Y U Z : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] Y) (K : W →L[ℝ] Z)
  (A : Icc (0:ℝ) T → V →L[ℝ] Y) (B : Icc (0:ℝ) T → W →L[ℝ] Z)
  (D : Icc (0:ℝ) T → X →L[ℝ] Y) (H : Icc (0:ℝ) T → U →L[ℝ] Z)
  (F : Icc (0:ℝ) T → V →L[ℝ] Z)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "π₀" => projIcc 0 T hT
local notation "G₀" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) K 0 : Type)
local notation "Y₀" => (Lp Y 2 τ : Type)
local notation "Y₁" => (Lp Z 2 τ : Type)
local notation "F₀" => (Lp X 2 τ : Type)
local notation "F₁" => (Lp U 2 τ : Type)
local notation "Sys" => PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁

open private ofGraphEquivalences from DufetelleMath.MathematicalFinance.CIRPhysicalJetResolutionOfEquivs

def IsPairedOrbitEquation (P : Sys) : Prop :=
  (∀ u, P.light u =ᵐ[τ] fun t => u.val.2 t + A (π₀ t) (u.val.1 t)) ∧
  (∀ v, P.heavy v =ᵐ[τ] fun t => v.val.2 t + B (π₀ t) (v.val.1 t)) ∧
  (∀ f, P.raw f =ᵐ[τ] fun t => D (π₀ t) (f t)) ∧
  (∀ f u, P.ranked f u =ᵐ[τ] fun t => H (π₀ t) (f t) + F (π₀ t) (u.val.1 t))

def CompatibleOrbitPair (S : F₁ →L[ℝ] F₀) (M : G₀ → G₁ → Prop) : Prop :=
  ∀ (f : F₁) (y : Y₀) (z : Y₁) (u : G₀) (v : G₁),
    (y =ᵐ[τ] fun t => D (π₀ t) (S f t)) →
    (z =ᵐ[τ] fun t => H (π₀ t) (f t)) →
    (y =ᵐ[τ] fun t => u.val.2 t + A (π₀ t) (u.val.1 t)) →
    IsForcedOrbitSolution hT K B F z u.val.1 v → M u v

def HasPairedOrbitResolution (S : F₁ →L[ℝ] F₀) (M : G₀ → G₁ → Prop) (a b : ℝ) : Prop :=
  ∃ P : Sys, IsPairedOrbitEquation hT J K A B D H F P ∧
    Nonempty (PairedGraphResolution P a b S M)

theorem exists_pairedOrbitResolution (S : F₁ →L[ℝ] F₀) (M : G₀ → G₁ → Prop) {a b : ℝ}
    (hA : HasBoundedOrbitInverse hT J A a) (hB : HasBoundedOrbitInverse hT K B b)
    (hD : ∃ L : F₀ →L[ℝ] Y₀, ∀ f, L f =ᵐ[τ] fun t => D (π₀ t) (f t))
    (hH : ∃ N : F₁ →L[ℝ] Y₁, ∀ f, N f =ᵐ[τ] fun t => H (π₀ t) (f t))
    (hF : ∃ R : Lp V 2 τ →L[ℝ] Y₁, ∀ x, R x =ᵐ[τ] fun t => F (π₀ t) (x t))
    (hm : CompatibleOrbitPair hT J K A B D H F S M) :
    HasPairedOrbitResolution hT J K A B D H F S M a b := by
  obtain ⟨E,he,ha⟩ := hA
  obtain ⟨C,hc,hb⟩ := hB
  obtain ⟨L,hl⟩ := hD
  obtain ⟨N,hn⟩ := hH
  obtain ⟨R,hr⟩ := hF
  let P : Sys := ⟨E.toContinuousLinearMap,C.toContinuousLinearMap,L,fun f u => N f + R u.val.1⟩
  let q := (ContinuousLinearMap.fst ℝ (Lp V 2 τ) Y₀).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL
  let u := E.symm.toContinuousLinearMap.comp (L.comp S)
  let v := C.symm.toContinuousLinearMap.comp (N + R.comp (q.comp u))
  have hu (f : F₁) : E (u f) = L (S f) := E.apply_symm_apply _
  have hv (f : F₁) : C (v f) = N f + R (u f).val.1 := C.apply_symm_apply _
  have hm' (f : F₁) : M (u f) (v f) := by
    refine hm f (L (S f)) (N f) (u f) (v f) (hl _) (hn _) ?_ ?_
    · exact (hu f) ▸ (he (u f))
    · exact (forcedOrbitSolution_iff hT K B F C hc R hr (N f) (u f).val.1 (v f)).mpr rfl
  refine ⟨P,⟨he,hc,hl,?_⟩,⟨ofGraphEquivalences P S M P.raw P.ranked rfl rfl E C rfl rfl
    ha hb (u.prod v) hm' (fun f => ⟨hu f,hv f⟩)⟩⟩
  intro f w
  refine (Lp.coeFn_add (N f) (R w.val.1)).trans ?_
  filter_upwards [hn f,hr w.val.1] with t ht ht'
  exact congrArg₂ (· + ·) ht ht'

end DufetelleMath.MathematicalFinance
