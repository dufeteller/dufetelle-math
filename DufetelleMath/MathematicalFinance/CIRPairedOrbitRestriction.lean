/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitSolution

/-! Initial restrictions preserve both coordinates of the graph
system and the contribution of the first graph to the second. -/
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

theorem pairedOrbitSolution_restrict {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (f : F₀) (g : F₁) (u : G₀) (v : G₁)
    (f' : Lp X 2 (volume.restrict (Ioc 0 t))) (g' : Lp U 2 (volume.restrict (Ioc 0 t)))
    (hf : (f : ℝ → X) =ᵐ[volume.restrict (Ioc 0 t)] f')
    (hg : (g : ℝ → U) =ᵐ[volume.restrict (Ioc 0 t)] g')
    (h : IsPairedOrbitSolution hT J K A B D H F f g u v) :
    let i : Icc (0:ℝ) t → Icc (0:ℝ) T := fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩
    IsPairedOrbitSolution ht J K (A ∘ i) (B ∘ i) (D ∘ i) (H ∘ i) (F ∘ i) f' g'
      (zeroTraceInitialIntervalRestriction htT J u) (zeroTraceInitialIntervalRestriction htT K v) := by
  intro i
  have hm : volume.restrict (Ioc 0 t) ≤ τ := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [ae_mono hm h,hf,hg,initialIntervalLpRestriction_ae htT u.val.1,
    initialIntervalLpRestriction_ae htT u.val.2,initialIntervalLpRestriction_ae htT v.val.1,
    initialIntervalLpRestriction_ae htT v.val.2,
    ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) t) measurableSet_Ioc]
    with x hx hfx hgx h₁ h₂ h₃ h₄ ht'
  have hy : x ∈ Icc (0:ℝ) t := ⟨ht'.1.le,ht'.2⟩
  have hz : x ∈ Icc (0:ℝ) T := ⟨hy.1,hy.2.trans htT⟩
  have hi : i (projIcc 0 t ht x) = π₀ x := by rw [projIcc_of_mem ht hy,projIcc_of_mem hT hz]
  change initialIntervalLpRestriction Y htT u.val.2 x +
    A (i (projIcc 0 t ht x)) (initialIntervalLpRestriction V htT u.val.1 x) =
    D (i (projIcc 0 t ht x)) (f' x) ∧ initialIntervalLpRestriction Z htT v.val.2 x +
    B (i (projIcc 0 t ht x)) (initialIntervalLpRestriction W htT v.val.1 x) =
    H (i (projIcc 0 t ht x)) (g' x) + F (i (projIcc 0 t ht x)) (initialIntervalLpRestriction V htT u.val.1 x)
  rw [h₁,h₂,h₃,h₄,hi,← hfx,← hgx]
  exact hx

end DufetelleMath.MathematicalFinance
