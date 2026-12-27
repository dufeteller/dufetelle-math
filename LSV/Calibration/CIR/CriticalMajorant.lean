/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalGate

/-!
# Majorizing the dual weight in the derivative of the squared norm
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


def majorant (L : F.Limit) (z : ℝ × ℝ) (n : ℕ) (y : ℝ) :=
  (1+bonus P.ν)^2/(radius n * mean L.p z) * (L.conditional (z,y)+L.reciprocal z n y)

theorem Fibre.majorant_integrable (h : L.Fibre z) (n : ℕ) :
    Integrable (L.majorant z n) ray :=
  (h.density.add (h.reciprocal_integrable n)).const_mul _

theorem Fibre.majorant_nonneg (h : L.Fibre z) (n : ℕ) (y : ℝ) :
    0 ≤ L.majorant z n y := by
  have hp := mean_pos L.p z
  have hr := radius_pos n
  exact mul_nonneg (by positivity) (add_nonneg (h.nonnegative y) (h.reciprocal_bounds n y).1)

theorem Fibre.majorant_bound (h : L.Fibre z) (n : ℕ) :
    ∀ᵐ y ∂ray, (multiplier P (radius n) y * L.root .price (z,y))^2 ≤
      L.majorant z n y * gate n y := by
  filter_upwards [h.horizontal,ae_restrict_mem measurableSet_Ioi] with y he hy
  have hp : 0 < y := hy
  have hr := radius_pos n
  have hm := mean_pos L.p z
  rcases le_or_gt y (radius n) with hh|hh
  · simp only [multiplier,chi,hh,ite_true,zero_div,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact mul_nonneg (h.majorant_nonneg _ _) (gate_bounds n hp).1
  obtain ⟨hl,hu⟩ := chi_bounds P.positive (radius n) y
  rw [mul_pow,he,multiplier,div_pow,majorant,reciprocal,
    indicator_of_mem (mem_Ici.mpr hh.le),gate,ite_eq_left hh.le]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sq_nonneg y))
    (div_nonneg (mul_nonneg hp.le (h.nonnegative y)) hm.le)).trans_eq ?_
  field_simp
  ring

def gain (P : Parameters) (C : ℝ) (n : ℕ) := 18*C*(1+bonus P.ν)^2/step n^4

theorem gain_nonneg (P : Parameters) (hc : 1 ≤ C) (n : ℕ) : 0 ≤ gain P C n := by
  have : 0 < C := by linarith
  unfold gain
  positivity

theorem Critical.majorant_total (h : L.Critical C z) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) :
    (∫ y, L.majorant z n y ∂ray) ≤ gain P C n * L.cut (radius n) z^2 := by
  have hh := h.toFibre
  have hp := mean_pos L.p z
  have hd := step_pos n
  have hr := radius_pos n
  have hu : 1/2 ≤ 1-L.residual (radius n) z := by
    linarith [(le_abs_self _).trans ((h.residual_bound hn).trans hs)]
  rw [hh.cut_eq,div_pow,sq_sqrt (hh.retention _).2.1,sq_sqrt hp.le]
  unfold majorant
  rw [integral_const_mul,integral_add h.density (hh.reciprocal_integrable _),h.mass]
  have hi : 1+(∫ y, L.reciprocal z n y ∂ray) ≤ 9*C/step n := by
    have hc : 1 ≤ C/step n := (one_le_div hd).mpr ((step_le n).trans h.large)
    exact (add_le_add hc (h.reciprocal_total n)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ (1+bonus P.ν)^2/(radius n * mean L.p z))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu hp.le) (gain_nonneg P h.large n))
  unfold gain radius
  field_simp
  ring
end Limit

end Sequence

end
end LSV.Calibration.CIR
