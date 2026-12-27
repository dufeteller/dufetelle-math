/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSourceSumNorm

/-! Positive margins and admissible perturbations in the periodic algebra. -/

open Metric Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private abbrev Cylinder (T : ℝ) := ↥(Icc 0 T) × PeriodicUnitCell

private theorem eval_add_pos_of_half_margin
    (f δ : Z (hT := hT) (s := s)) (tx : Cylinder T) {m : ℝ}
    (hm : 0 < m) (hf : m ≤ PeriodicSobolevTimeAlgebra.evalAlgHom tx f)
    (hδ : ‖δ‖ ≤ m/2) : 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx (f+δ) := by
  let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
  have he : |ev δ| ≤ m/2 := (Analysis.norm_algHom_apply_le ev δ).trans hδ
  rw [map_add]
  exact lt_of_lt_of_le (by linarith : 0 < m/2)
    (show m/2 ≤ ev f + ev δ by linarith only [hf, (abs_le.mp he).1])

/-- The half-margin in the periodic algebra radius preserves positive density,
local variance, factor variance and factor volatility, and strict interior correlation. -/
theorem periodicPhysicalIncrements_eval_admissible
    (p a v ρ η : Z (hT := hT) (s := s))
    (δ : Fin 6 → Z (hT := hT) (s := s)) {m : ℝ} (hm : 0 < m) (hδ : ‖δ‖ ≤ m/2)
    (tx : Cylinder T) :
    let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
    m ≤ ev p → m ≤ ev a → m ≤ ev v → m ≤ ev η → |ev ρ| ≤ 1-m →
      0 < ev (p+δ 0) ∧ 0 < ev (a+δ 1) ∧ 0 < ev (v+δ 2) ∧
        0 < ev (η+δ 4) ∧ |ev (ρ+δ 3)| < 1 := by
  intro ev hp ha hv hη hρ
  have hb (i : Fin 6) : ‖δ i‖ ≤ m/2 := (norm_le_pi_norm δ i).trans hδ
  refine ⟨eval_add_pos_of_half_margin p _ tx hm hp (hb 0),
    eval_add_pos_of_half_margin a _ tx hm ha (hb 1),
    eval_add_pos_of_half_margin v _ tx hm hv (hb 2),
    eval_add_pos_of_half_margin η _ tx hm hη (hb 4), ?_⟩
  rw [map_add]
  have eρ : |ev (δ 3)| ≤ m/2 := (Analysis.norm_algHom_apply_le ev (δ 3)).trans (hb 3)
  exact (abs_add_le _ _).trans_lt (by linarith only [hρ,eρ,hm])

/-- On a compact cylinder, strictly admissible reference fields have a common positive margin. -/
theorem exists_periodicPhysicalReference_margin
    (p a v ρ η : Z (hT := hT) (s := s))
    (hp : ∀ tx : Cylinder T, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx p)
    (ha : ∀ tx : Cylinder T, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx a)
    (hv : ∀ tx : Cylinder T, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx v)
    (hη : ∀ tx : Cylinder T, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx η)
    (hρ : ∀ tx : Cylinder T, |PeriodicSobolevTimeAlgebra.evalAlgHom tx ρ| < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ tx : Cylinder T,
      let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
      m ≤ ev p ∧ m ≤ ev a ∧ m ≤ ev v ∧ m ≤ ev η ∧ |ev ρ| ≤ 1 - m := by
  let eval (w : Z (hT := hT) (s := s)) (tx : Cylinder T) := PeriodicSobolevTimeAlgebra.evalAlgHom tx w
  have cont (w : Z (hT := hT) (s := s)) : Continuous (eval w) := by
    have hs : 4 ≤ s := Fact.out
    change Continuous (fun tx : Cylinder T =>
      periodicUnitSobolevToContinuous (show 2 ≤ s+1 by omega) (w.toGraph.val.1 tx.1) tx.2)
    exact continuous_eval.comp
      (((periodicUnitSobolevToContinuous (show 2 ≤ s+1 by omega)).continuous.comp
        (w.toGraph.val.1.continuous.comp continuous_fst)).prodMk continuous_snd)
  let margin (tx : Cylinder T) := min (eval p tx)
    (min (eval a tx) (min (eval v tx) (min (eval η tx) (1 - |eval ρ tx|))))
  have cm : Continuous margin := (cont p).min
    ((cont a).min ((cont v).min ((cont η).min (continuous_const.sub (cont ρ).abs))))
  let tx₀ : Cylinder T := (⟨0, left_mem_Icc.mpr hT⟩, ⟨(0,0), by simp [Set.mem_Icc]⟩)
  let _ : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨tx, _, ht⟩ := isCompact_univ.exists_isMinOn ⟨tx₀, mem_univ _⟩ cm.continuousOn
  refine ⟨margin tx, ?_, ?_⟩
  · exact lt_min (hp tx) (lt_min (ha tx) (lt_min (hv tx) (lt_min (hη tx) (sub_pos.mpr (hρ tx)))))
  · intro y
    have hb : margin tx ≤ margin y := ht (mem_univ _)
    change margin tx ≤ min (eval p y) _ at hb
    simp only [le_min_iff] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, by linarith only [hb.2.2.2.2]⟩

set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The state-and-data half-margin guarantees admissibility after a contractive
embedding of the coefficient increments into the periodic time algebra. -/
theorem periodicSumIncrements_eval_admissible
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → Z (hT := hT) (s := s)) (hK : ∀ d, ‖K d‖ ≤ ‖d‖)
    (p a v ρ η : Z (hT := hT) (s := s)) {m : ℝ} (hm : 0 < m)
    (z : PeriodicStateDataIncrements hT s D)
    (hz : ‖z‖ ≤ m/2) (tx : Cylinder T) :
    let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
    let δ := periodicSumNormIncrements K z
    m ≤ ev p → m ≤ ev a → m ≤ ev v → m ≤ ev η → |ev ρ| ≤ 1-m →
      0 < ev (p+δ 0) ∧ 0 < ev (a+δ 1) ∧ 0 < ev (v+δ 2) ∧
        0 < ev (η+δ 4) ∧ |ev (ρ+δ 3)| < 1 := by
  intro ev δ hp ha hv hη hρ
  let E := PeriodicStateDataIncrements hT s D
  let W := Fin 6 → Z (hT := hT) (s := s)
  let L : E →L[ℝ] W := periodicSumNormIncrements K
  have hL : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := W) L ≤ 1 :=
    norm_periodicSumNormIncrements_le_one K hK
  have hδ : ‖δ‖ ≤ m/2 := by
    change ‖L z‖ ≤ m/2
    exact ((L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hL)).trans hz
  exact periodicPhysicalIncrements_eval_admissible p a v ρ η δ hm hδ tx hp ha hv hη hρ

end DufetelleMath.MathematicalFinance
