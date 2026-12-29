/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitRestriction

/-! Any two paired resolutions of the same initial path give
identical restricted solutions, for input currents agreeing there. -/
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

theorem pairedOrbitResolution_causal {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {P : Sys} (hp : IsPairedOrbitEquation hT J K A B D H F P)
    {Q : PairedGraphEquation (Lp X 2 (volume.restrict (Ioc 0 t))) (Lp U 2 (volume.restrict (Ioc 0 t)))
      (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 t)) J 0) (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 t)) K 0)
      (Lp Y 2 (volume.restrict (Ioc 0 t))) (Lp Z 2 (volume.restrict (Ioc 0 t)))}
    (hq : let i : Icc (0:ℝ) t → Icc (0:ℝ) T := fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩
      IsPairedOrbitEquation ht J K (A ∘ i) (B ∘ i) (D ∘ i) (H ∘ i) (F ∘ i) Q)
    {a b : ℝ} {S : F₁ → F₀} {M : G₀ → G₁ → Prop}
    {S' : Lp U 2 (volume.restrict (Ioc 0 t)) → Lp X 2 (volume.restrict (Ioc 0 t))}
    {M' : (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 t)) J 0 : Type) →
      (zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 t)) K 0 : Type) → Prop}
    (R : PairedGraphResolution P a b S M) (R' : PairedGraphResolution Q a b S' M')
    (f : F₀) (f' : Lp X 2 (volume.restrict (Ioc 0 t)))
    (g : F₁) (g' : Lp U 2 (volume.restrict (Ioc 0 t))) (hs : S g = f) (hs' : S' g' = f')
    (hf : (f : ℝ → X) =ᵐ[volume.restrict (Ioc 0 t)] f')
    (hg : (g : ℝ → U) =ᵐ[volume.restrict (Ioc 0 t)] g') :
    zeroTraceInitialIntervalRestriction htT J (R.solve g).1 = (R'.solve g').1 ∧
    zeroTraceInitialIntervalRestriction htT K (R.solve g).2 = (R'.solve g').2 := by
  let i : Icc (0:ℝ) t → Icc (0:ℝ) T := fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩
  have he := (pairedOrbitResolution_iff hT J K A B D H F hp R f g hs
    (R.solve g).1 (R.solve g).2).mpr rfl
  have hr := pairedOrbitSolution_restrict hT J K A B D H F ht htT
    f g _ _ f' g' hf hg he
  have hl := (pairedOrbitResolution_iff ht J K (A ∘ i) (B ∘ i) (D ∘ i) (H ∘ i) (F ∘ i)
    hq R' f' g' hs' _ _).mp hr
  exact ⟨congrArg Prod.fst hl,congrArg Prod.snd hl⟩

end DufetelleMath.MathematicalFinance
