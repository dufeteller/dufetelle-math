/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwiseUnitSeries

/-! Identification and uniform estimates for the scalar quotient and its positive root. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

private theorem scalarRoots_forward {h p k z w : ℝ} (hh : 0 < 1+h) (hp : 0 < 1+p)
    (hk : 0 < 1+k) (hw : 0 < 1+w)
    (ez : z = h+p-k + (h*p-z*k))
    (ew : w = (1/2)*(h+p-k) + (1/2)*(h*p-z*k-w*w)) :
    let q := (1+h)*(1+p)/(1+k)
    0 < q ∧ 1+z = q ∧ 1+w = Real.sqrt q := by
  intro q
  have he : 1+z = q := (eq_div_iff hk.ne').mpr (by linarith only [ez])
  refine ⟨div_pos (mul_pos hh hp) hk, he, ?_⟩
  apply Eq.symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hw).mpr
  rw [← he]
  linarith only [ez, ew]

private theorem scalarRoots_reverse {h p k z w : ℝ}
    (hq : 0 < (1+h)*(1+p)/(1+k))
    (hz : 1+z = (1+h)*(1+p)/(1+k))
    (hw : 1+w = Real.sqrt ((1+h)*(1+p)/(1+k))) :
    z = h+p-k + (h*p-z*k) ∧ w = (1/2)*(h+p-k) + (1/2)*(h*p-z*k-w*w) := by
  have hk : 1+k ≠ 0 := by
    intro he
    rw [he, div_zero] at hq
    exact lt_irrefl _ hq
  have he := (eq_div_iff hk).mp hz
  have hs : (1+w)^2 = 1+z := by rw [hw,Real.sq_sqrt hq.le,hz]
  constructor
  · linarith only [he]
  · linarith only [he,hs]

section Pointwise

variable {Y Ω : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Y Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable {h p k z w : PointwiseBanachAlgebra D}

/-- Faithful evaluation recovers the polynomial equations from the physical values.
No norm restriction is needed in this direction. -/
theorem uniformScalarRoots_of_eval
    (he : ∀ t : Ω, let q := (1+ev t h)*(1+ev t p)/(1+ev t k); 0 < q ∧ ev t (1+z) = q ∧ ev t (1+w) = Real.sqrt q) :
    z = h+p-k + (h*p-z*k) ∧
    w = (1/2 : ℝ) • (h+p-k) + (1/2 : ℝ) • (h*p-z*k-w*w) := by
  have H (t : Ω) :
      ev t z = ev t h + ev t p - ev t k + (ev t h * ev t p - ev t z * ev t k) ∧
      ev t w = (1/2)*(ev t h + ev t p - ev t k) +
        (1/2)*(ev t h * ev t p - ev t z * ev t k - ev t w * ev t w) := by
    obtain ⟨hq,hz,hw⟩ := he t
    simp only [map_add,map_one] at hz hw
    exact scalarRoots_reverse hq hz hw
  constructor
  · refine PointwiseBanachAlgebra.ext_eval (D := D) ?_
    intro t
    simp only [map_add,map_sub,map_mul]
    exact (H t).1
  · refine PointwiseBanachAlgebra.ext_eval (D := D) ?_
    intro t
    simp only [map_add,map_sub,map_mul,map_smul,smul_eq_mul]
    exact (H t).2

variable [CompleteSpace Y]

private theorem one_add_eval_pos_of_half {x : A} (hx : ‖x‖ ≤ 1/2) (t : Ω) :
    0 < 1 + ev t x := by
  have h : |ev t x| ≤ 1/2 := (norm_algHom_apply_le (ev t) x).trans hx
  linarith only [(abs_le.mp h).1]

/-- On the fixed half-ball the polynomial equations select the positive
quotient and the positive root at every point. There is no smallness
assumption on the unknown quotient increment z. -/
theorem uniformScalarRoots_iff (hh : ‖h‖ ≤ 1/2) (hp : ‖p‖ ≤ 1/2)
    (hk : ‖k‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    (z = h+p-k + (h*p-z*k) ∧
      w = (1/2 : ℝ) • (h+p-k) + (1/2 : ℝ) • (h*p-z*k-w*w)) ↔
    ∀ t : Ω, let q := (1+ev t h)*(1+ev t p)/(1+ev t k); 0 < q ∧ ev t (1+z) = q ∧ ev t (1+w) = Real.sqrt q := by
  refine ⟨?_,uniformScalarRoots_of_eval D (h := h) (p := p) (k := k) (z := z) (w := w)⟩
  rintro ⟨ez,ew⟩ t
  have ez' := congrArg (ev t) ez
  have ew' := congrArg (ev t) ew
  simp only [map_add,map_sub,map_mul,map_smul,smul_eq_mul] at ez' ew'
  simp only [map_add,map_one]
  exact scalarRoots_forward (one_add_eval_pos_of_half D hh t) (one_add_eval_pos_of_half D hp t)
    (one_add_eval_pos_of_half D hk t) (one_add_eval_pos_of_half D hw t) ez' ew'

end Pointwise

section Bounds

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {h p k z w : E}

/-- The quotient and root increments have estimates independent of the algebra,
the norm of its unit, and the length of the time interval. -/
theorem uniformScalarRoots_bounds (hh : ‖h‖ ≤ 1/2) (hk : ‖k‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (ez : z = h+p-k + (h*p-z*k))
    (ew : w = (1/2 : ℝ) • (h+p-k) + (1/2 : ℝ) • (h*p-z*k-w*w)) :
    let M := max ‖h‖ (max ‖p‖ ‖k‖)
    ‖z‖ ≤ 7*M ∧ ‖w‖ ≤ (14/3)*M := by
  intro M
  have mh : ‖h‖ ≤ M := le_max_left _ _
  have mp : ‖p‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have mk : ‖k‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have e₁ : ‖h+p-k‖ ≤ 3*M := by
    linarith only [norm_sub_le (h+p) k,norm_add_le h p,mh,mp,mk]
  have e₂ : ‖h*p‖ ≤ (1/2)*M :=
    (norm_mul_le h p).trans (mul_le_mul hh mp (norm_nonneg _) (by norm_num))
  have e₃ : ‖z*k‖ ≤ ‖z‖*(1/2) :=
    (norm_mul_le z k).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
  have bz : ‖z‖ ≤ 7*M := by
    have H := (congrArg norm ez).trans_le (norm_add_le _ _)
    linarith only [H,e₁,e₂,e₃,norm_sub_le (h*p) (z*k)]
  refine ⟨bz,?_⟩
  have e₄ : ‖w*w‖ ≤ ‖w‖*(1/2) :=
    (norm_mul_le w w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have he : w = (1/2 : ℝ) • (z-w*w) := by
    refine ew.trans ?_
    rw [← smul_add, ← add_sub_assoc, ← ez]
  have H := congrArg norm he
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at H
  linarith only [H, norm_sub_le z (w*w), e₄,bz]

/-- The two additional scalar unknowns stay within a common multiple of
the input size, allowing a uniqueness neighborhood in the state variable. -/
theorem uniformScalarRoots_max_le (hh : ‖h‖ ≤ 1/2) (hk : ‖k‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (ez : z = h+p-k + (h*p-z*k))
    (ew : w = (1/2 : ℝ) • (h+p-k) + (1/2 : ℝ) • (h*p-z*k-w*w)) :
    max ‖z‖ ‖w‖ ≤ 7 * max ‖h‖ (max ‖p‖ ‖k‖) := by
  obtain ⟨hz',hw'⟩ := uniformScalarRoots_bounds hh hk hw ez ew
  exact max_le hz' (hw'.trans (mul_le_mul_of_nonneg_right (by norm_num)
    ((norm_nonneg h).trans (le_max_left _ _))))

end Bounds

end DufetelleMath.MathematicalFinance.BanachLSV
