/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MixedSchurComplement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-! Independence of the note quote after curve and put calibration,
and nonidentification of risk across calibration sections. -/

open Set Filter Metric
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Elimination of the existing put block changes the additional
note column only at order δ^(3/2) under the stated bounds. -/
theorem abs_terminal_note_schur_correction_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] F) (P : E →L[ℝ] ℝ) (v : F)
    {δ a b c : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hInv : ‖(A.symm : F →L[ℝ] E)‖ ≤ a/δ) (hP : ‖P‖ ≤ b*δ)
    (hv : ‖v‖ ≤ c*δ*Real.sqrt δ) :
    |P (A.symm v)| ≤ b*a*c*δ*Real.sqrt δ := by
  have hA := (ContinuousLinearMap.le_opNorm (A.symm : F →L[ℝ] E) v).trans
    (mul_le_mul hInv hv (norm_nonneg _) (div_nonneg ha hδ.le))
  change ‖A.symm v‖ ≤ _ at hA
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖P‖*‖A.symm v‖ := ContinuousLinearMap.le_opNorm P _
    _ ≤ (b*δ)*(a/δ*(c*δ*Real.sqrt δ)) := mul_le_mul hP hA (norm_nonneg _) (mul_nonneg hb hδ.le)
    _ = _ := by field_simp [hδ.ne']

/-- A terminal-note main column of order δ survives an error of
order δ^(3/2) on a sufficiently short positive window. -/
theorem terminal_note_schur_ne_zero {δ m C d e : ℝ} (hδ : 0 < δ)
    (hd : m*δ ≤ |d|) (he : |e| ≤ C*δ*Real.sqrt δ) (hWidth : C*Real.sqrt δ < m) :
    d+e ≠ 0 := by
  intro h
  have heq : e = -d := eq_neg_of_add_eq_zero_right h
  have hh := mul_lt_mul_of_pos_right hWidth hδ
  rw [heq,abs_neg] at he
  linarith only [hd,he,show C*δ*Real.sqrt δ < m*δ from by nlinarith only [hh]]

/-- Once the joint calibration has an open range, the note price can
change in that range while the original curve and strike quotes
stay fixed. -/
theorem exists_two_calibrations_same_quotes_different_note
    {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (P : E → ℝ) (G : (F × ℝ) → E) {q₀ : F} {p₀ : ℝ}
    {V : Set (F × ℝ)} (hV : IsOpen V) (h₀ : (q₀,p₀) ∈ V)
    (hQ : ∀ p ∈ V, Q (G p) = p.1) (hP : ∀ p ∈ V, P (G p) = p.2) :
    ∃ x y : E, Q x = q₀ ∧ Q y = q₀ ∧ P x ≠ P y := by
  obtain ⟨r,hr,hrBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h₀)
  have hR : (q₀,p₀+r/2) ∈ V := hrBall (by
    rw [mem_ball,Prod.dist_eq,dist_self,dist_eq_norm,add_sub_cancel_left,Real.norm_of_nonneg (by positivity),max_eq_right (by positivity)]
    linarith only [hr])
  refine ⟨G (q₀,p₀),G (q₀,p₀+r/2),hQ _ h₀,hQ _ hR,?_⟩
  rw [hP _ h₀,hP _ hR]
  linarith only [hr]

/-- The same center law has local calibration sections with
arbitrarily prescribed continuous linear note risk, when the
augmented quote map has a local inverse. -/
theorem exists_calibration_section_with_prescribed_note_risk
    {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (P : E → ℝ) (G : (F × ℝ) → E) {q₀ : F} {p₀ : ℝ}
    {V : Set (F × ℝ)} (hV : IsOpen V) (h₀ : (q₀,p₀) ∈ V)
    (hQ : ∀ p ∈ V, Q (G p) = p.1) (hP : ∀ p ∈ V, P (G p) = p.2)
    (L : F →L[ℝ] ℝ) :
    ∃ s : F → E, s q₀ = G (q₀,p₀) ∧
      (∀ᶠ y in 𝓝 q₀, Q (s y) = y) ∧
      HasFDerivAt (fun y => P (s y)) L q₀ := by
  let lift := fun y : F => (y,p₀+L (y-q₀))
  let s := G ∘ lift
  have hCenter : lift q₀ = (q₀,p₀) := by simp [lift]
  have hc : Continuous lift := by
    dsimp only [lift]
    fun_prop
  have hE : ∀ᶠ y in 𝓝 q₀, lift y ∈ V := hc.continuousAt (by rw [hCenter]; exact hV.mem_nhds h₀)
  have hPay : (fun y => p₀+L (y-q₀)) =ᶠ[𝓝 q₀] fun y => P (s y) :=
    hE.mono fun y hy => (hP _ hy).symm
  have hDer : HasFDerivAt (fun y => p₀+L (y-q₀)) L q₀ := by
    have h := L.hasFDerivAt.comp q₀ ((hasFDerivAt_id q₀).sub_const q₀)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.const_add p₀
  refine ⟨s,by change G (lift q₀) = _; rw [hCenter],hE.mono ?_,hDer.congr_of_eventuallyEq hPay.symm⟩
  intro y hy
  exact hQ _ hy

end DufetelleMath.MathematicalFinance
