/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarLeibnizAction

/-! Composition of analytic flux corrections near the unperturbed coefficient. -/

open Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {E D Z X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Str[" F "]" => (Σ G : NormedAddCommGroup F, @NormedSpace ℝ F _ G.toSeminormedAddCommGroup)
local notation "Pure" => (Z → Z → Y → Prop)
local notation "Inter" => (Z → Z → X → Y → Prop)
local notation "Diag" => (D → Y → Y → Prop)
local notation "Corr[" F "]" => (F → Z → Z → X → Y → Prop)

/-- The perturbation vanishes for all scalar inputs and all states at the
reference coefficients. Its physical description holds for all those inputs
in a common neighborhood of the coefficient origin. -/
def HasAnalyticSourceCorrection (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y]) (R : Corr[E]) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := ρ.1
  letI := ρ.2
  letI := δ.1
  letI := δ.2
  ∃ S : E → (Z × Z) → X → Y,
    (∀ z x, AnalyticAt ℝ (fun v : E × (Z × Z) × X => S v.1 v.2.1 v.2.2) (0,z,x)) ∧
    (∀ z x, S 0 z x = 0) ∧ ∀ᶠ e in 𝓝 (0 : E), ∀ z p x, R e z p x (S e (z,p) x)

theorem HasScalarLeibnizAction.correction {σ : Str[Z]} {ρ : Str[X]} {δ : Str[Y]}
    {R₀ R₁ : Pure} {Q₀ Q₁ : Inter} {P₀ P₁ : Diag} {k l C : ℝ}
    (h : HasScalarLeibnizAction σ ρ δ R₀ R₁ Q₀ Q₁ P₀ P₁ k l C) :
    HasAnalyticSourceCorrection σ ρ δ (IsScalarLeibnizAction δ R₀ R₁ Q₀ Q₁ P₀ P₁) := by
  obtain ⟨S,ha,_,hz,he⟩ := h
  exact ⟨S,fun z x => ha (0,z,x),hz,Eventually.of_forall he⟩

private theorem analyticSource_comp [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : D → (Z × Z) → X → Y)
    (h : ∀ z x, AnalyticAt ℝ (fun v : D × (Z × Z) × X => S v.1 v.2.1 v.2.2) (0,z,x))
    (d : E → D) (hd : AnalyticAt ℝ d 0) (hz : d 0 = 0) (z : Z × Z) (x : X) :
    AnalyticAt ℝ (fun v : E × (Z × Z) × X => S (d v.1) v.2.1 v.2.2) (0,z,x) := by
  let p : E × (Z × Z) × X := (0,z,x)
  have he : AnalyticAt ℝ (fun v : E × (Z × Z) × X => (d v.1,v.2)) p :=
    (hd.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
  have ha : AnalyticAt ℝ (fun v : D × (Z × Z) × X => S v.1 v.2.1 v.2.2) (d 0,z,x) :=
    hz.symm ▸ h z x
  exact ha.comp (f := fun v : E × (Z × Z) × X => (d v.1,v.2)) he

/-- Two analytic substitutions into two source actions, with a simultaneous
physical realization on the coefficient neighborhood. -/
theorem hasAnalyticSourceCorrection_sum (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y])
    (R Q : Corr[D]) (P : Corr[E]) (H : E → D → D → Prop)
    (hR : HasAnalyticSourceCorrection σ ρ δ R) (hQ : HasAnalyticSourceCorrection σ ρ δ Q)
    (hh : ∃ f g : E → D, AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ f 0 = 0 ∧ g 0 = 0 ∧
      ∀ᶠ e in 𝓝 (0 : E), H e (f e) (g e))
    (hP : letI := δ.1; ∀ e f g, H e f g → ∀ z p x u v, R f z p x u → Q g z p x v →
      P e z p x (u+v)) :
    HasAnalyticSourceCorrection σ ρ δ P := by
  let _ := σ.1
  let _ := σ.2
  let _ := ρ.1
  let _ := ρ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨S,ha,h₀,he⟩ := hR
  obtain ⟨T,hb,h₁,hi⟩ := hQ
  obtain ⟨f,g,hf,hg,hz,hw,hh⟩ := hh
  refine ⟨fun e z x => S (f e) z x + T (g e) z x,fun z x =>
    (analyticSource_comp S ha f hf hz z x).add (analyticSource_comp T hb g hg hw z x),?_,?_⟩
  · intro z x
    change S (f 0) z x + T (g 0) z x = 0
    rw [hz,hw,h₀,h₁,add_zero]
  · have ft : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hz] using hf.continuousAt.tendsto
    have gt : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hw] using hg.continuousAt.tendsto
    filter_upwards [hh,ft.eventually he,gt.eventually hi] with e h h' h'' z p x
    exact hP e _ _ h z p x _ _ (h' z p x) (h'' z p x)

/-- Relation retaining the common profile and the two physical sources. -/
def IsSourceCorrectionSum (δ : Str[Y]) (R Q : Corr[D]) (H : E → D → D → Prop)
    (e : E) (z p : Z) (x : X) (y : Y) : Prop :=
  letI := δ.1
  ∃ (f g : D) (u v : Y), H e f g ∧ R f z p x u ∧ Q g z p x v ∧ y = u + v

theorem hasAnalyticSourceCorrection_substitute (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y])
    (R Q : Corr[D]) (H : E → D → D → Prop)
    (hR : HasAnalyticSourceCorrection σ ρ δ R) (hQ : HasAnalyticSourceCorrection σ ρ δ Q)
    (hh : ∃ f g : E → D, AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ f 0 = 0 ∧ g 0 = 0 ∧
      ∀ᶠ e in 𝓝 (0 : E), H e (f e) (g e)) :
    HasAnalyticSourceCorrection σ ρ δ (IsSourceCorrectionSum δ R Q H) :=
  hasAnalyticSourceCorrection_sum σ ρ δ R Q _ H hR hQ hh
    (fun _ f g he _ _ _ u v hu hv => ⟨f,g,u,v,he,hu,hv,rfl⟩)

end DufetelleMath.MathematicalFinance
