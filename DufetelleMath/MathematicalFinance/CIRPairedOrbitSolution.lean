/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitResolution

/-! Equations of a paired resolution at almost every time. Either
choice of the bounded graph inverses gives the same solution. -/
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

def IsPairedOrbitSolution (f : F₀) (g : F₁) (u : G₀) (v : G₁) : Prop :=
  ∀ᵐ t ∂τ, (u.val.2 t + A (π₀ t) (u.val.1 t) = D (π₀ t) (f t)) ∧
    v.val.2 t + B (π₀ t) (v.val.1 t) = H (π₀ t) (g t) + F (π₀ t) (u.val.1 t)

variable {P : PairedGraphEquation (Lp X 2 (volume.restrict (Ioc 0 T))) (Lp U 2 (volume.restrict (Ioc 0 T)))
  (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) K 0)
  (Lp Y 2 (volume.restrict (Ioc 0 T))) (Lp Z 2 (volume.restrict (Ioc 0 T)))}

theorem pairedOrbitSolution_iff (hp : IsPairedOrbitEquation hT J K A B D H F P)
    (f : F₀) (g : F₁) (u : G₀) (v : G₁) :
    IsPairedOrbitSolution hT J K A B D H F f g u v ↔
      P.light u = P.raw f ∧ P.heavy v = P.ranked g u := by
  rw [Lp.ext_iff,Lp.ext_iff]
  unfold Filter.EventuallyEq
  rw [← Filter.eventually_and]
  apply Filter.eventually_congr
  filter_upwards [hp.1 u,hp.2.1 v,hp.2.2.1 f,hp.2.2.2 g u] with t hl hh hf hg
  rw [hl,hh,hf,hg]

theorem pairedOrbitResolution_iff (hp : IsPairedOrbitEquation hT J K A B D H F P)
    {a b : ℝ} {S : F₁ → F₀} {M : G₀ → G₁ → Prop} (R : PairedGraphResolution P a b S M)
    (f : F₀) (g : F₁) (hs : S g = f) (u : G₀) (v : G₁) :
    IsPairedOrbitSolution hT J K A B D H F f g u v ↔ (u,v) = R.solve g := by
  rw [pairedOrbitSolution_iff hT J K A B D H F hp]
  have hl := R.light f g hs
  have hh := R.heavy g
  constructor
  · intro h
    have hu := cirPhysicalJet_injective R.invLight (h.1.trans hl.symm)
    refine Prod.ext hu (cirPhysicalJet_injective R.invHeavy ?_)
    exact h.2.trans ((congrArg (P.ranked g) hu).trans hh.symm)
  · intro he
    have hu : u = (R.solve g).1 := congrArg Prod.fst he
    have hv : v = (R.solve g).2 := congrArg Prod.snd he
    rw [hu,hv]
    exact ⟨hl,hh⟩

end DufetelleMath.MathematicalFinance
