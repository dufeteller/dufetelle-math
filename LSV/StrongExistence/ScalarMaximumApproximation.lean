/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothAbsoluteComparison

/-! Selection of the scalar coefficient in the smooth maximum argument.
The coefficients themselves need not be continuous in the state. -/

open Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- Smooth approximation of the ordered selection of two positions. -/
noncomputable def smoothScalarMaximum (ε x y : ℝ) : ℝ :=
  (x + y + smoothAbsolute ε (x - y)) / 2

/-- Weight of the first position in the derivative of the smooth maximum. -/
noncomputable def smoothScalarMaximumWeight (ε x y : ℝ) : ℝ :=
  (1 + deriv (smoothAbsolute ε) (x - y)) / 2

theorem smoothScalarMaximum_tendsto
    (x y : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => smoothScalarMaximum (ε n) x y) atTop (𝓝 (max x y)) := by
  have hc : Continuous (fun e => smoothScalarMaximum e x y) := by
    unfold smoothScalarMaximum smoothAbsolute
    fun_prop
  have h0 : smoothScalarMaximum 0 x y = max x y := by
    unfold smoothScalarMaximum smoothAbsolute
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs, sub_zero]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
      ring
  simpa only [Function.comp_def, h0] using hc.continuousAt.tendsto.comp hε

theorem smoothScalarMaximumWeight_mem_Icc (ε x y : ℝ) (hε : 0 < ε) :
    smoothScalarMaximumWeight ε x y ∈ Set.Icc 0 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (smoothAbsolute_abs_deriv_le_one ε (x-y) hε)
  dsimp only [smoothScalarMaximumWeight]
  exact ⟨by linarith, by linarith⟩

/-- The soft selection of two coefficient values tends to the value at
the maximum. At equality the two values coincide, so continuity of the
coefficient is unnecessary even for the drift. -/
theorem smoothScalarMaximumWeight_blend_tendsto
    (x y u v : ℝ) (heq : x = y → u = v)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => smoothScalarMaximumWeight (ε n) x y * u +
      (1 - smoothScalarMaximumWeight (ε n) x y) * v) atTop
      (𝓝 (if y ≤ x then u else v)) := by
  by_cases hxy : x = y
  · have huv := heq hxy
    subst y
    subst v
    rw [ite_eq_left le_rfl]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).congr'
      (Eventually.of_forall (fun n => by ring))
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hxy
  let W := fun e => (1 + (x-y) / Real.sqrt ((x-y)^2 + e^2)) / 2
  have hc : ContinuousAt W 0 := by
    have hz : Real.sqrt ((x-y)^2 + (0 : ℝ)^2) ≠ 0 := by simpa [Real.sqrt_sq_eq_abs] using abs_ne_zero.mpr hd
    dsimp only [W]
    fun_prop
  have hW : Tendsto (fun n => smoothScalarMaximumWeight (ε n) x y) atTop (𝓝 (W 0)) :=
    (hc.tendsto.comp hεlim).congr' (Eventually.of_forall (fun n => by
      exact congrArg (fun z : ℝ => (1+z)/2) ((smoothAbsolute_hasDerivAt (ε n) (x-y) (hε n)).deriv).symm))
  have hComplement : Tendsto (fun n => 1 - smoothScalarMaximumWeight (ε n) x y)
      atTop (𝓝 (1 - W 0)) := tendsto_const_nhds.sub hW
  have ht := (hW.mul_const u).add (hComplement.mul_const v)
  have he : W 0 * u + (1 - W 0) * v = if y ≤ x then u else v := by
    dsimp only [W]
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    by_cases hle : y ≤ x
    · rw [ite_eq_left hle, abs_of_pos (lt_of_le_of_ne (sub_nonneg.mpr hle) hd.symm), div_self hd]
      ring
    · rw [ite_eq_right hle, abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]
      field_simp [hd]
      ring
  simpa only [he] using ht

end LSV
