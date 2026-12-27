/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarScores
import LSV.Interval.ConditionalBounds

/-!
# The scalar remainder on each physical fibre

Apply Young separately to the constant and score terms. The two
powers are precisely h from the coefficient assumptions and the
conjugate exponent. Neither an unweighted second moment of 1/w nor
a uniform lower bound on the conditional moment is used.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

private theorem young_sq {h s u : ℝ} (hh : h.HolderConjugate s) (hu : 0 ≤ u) (v : ℝ) :
    u*v^2 ≤ u^h + |v|^(2*s) := by
  have he : |v|^(2*s) = (v^2)^s := by
    rw [Real.rpow_mul (abs_nonneg _),Real.rpow_two,sq_abs]
  rw [he]
  refine (Real.young_inequality_of_nonneg hu (sq_nonneg v) hh).trans (add_le_add ?_ ?_)
  · exact div_le_self (Real.rpow_nonneg hu _) hh.lt.le
  exact div_le_self (Real.rpow_nonneg (sq_nonneg _) _) hh.symm.lt.le

theorem scalar_source_bound {h s u t T : ℝ} (hh : h.HolderConjugate s) (hu : 0 ≤ u)
    (ht : t ∈ Icc 0 T) (v : ℝ) :
    t^2 * (1+v^2) * u ≤ 2*u^h + (T^(2*s) + |t*v|^(2*s)) := by
  have hs := hh.symm.pos
  have he := Real.rpow_le_rpow (abs_nonneg t)
    ((abs_of_nonneg ht.1).trans_le ht.2) (by positivity : 0 ≤ 2*s)
  linarith [young_sq hh hu t,young_sq hh hu (t*v)]

def Model.source (d : Model) (t x v : ℝ) (ν : Measure ℝ) (y : ℝ) :=
  t^2 * (1+v^2) * (d.weight t x ν y)⁻¹

theorem Bounds.fibre_source (B : Bounds P D) {s : ℝ} (hh : B.h.HolderConjugate s) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 d.T, ∀ x v : ℝ, ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → (∀ᵐ y ∂ν, y ∈ d.I) → Integrable (fun y => P.R (t,y)) ν →
      Integrable (d.source t x v ν) ν ∧
      (∫ y, d.source t x v ν y ∂ν) ≤ K * (∫ y, P.R (t,y) ∂ν) +
        (d.T^(2*s) + |t*v|^(2*s)) := by
  obtain ⟨C,hC,h⟩ := B.normalized_moments B.h B.one_lt B.lt_max
  refine ⟨2*C,by positivity,fun t ht x v ν hν hl hR => ?_⟩
  obtain ⟨_,_,hm,_,_,hi,_,hb⟩ := h t ht x ν hν hl hR
  let a := d.T^(2*s) + |t*v|^(2*s)
  have hc : Integrable (fun _ => a) ν := integrable_const _
  have hpos : ∀ᵐ y ∂ν, 0 ≤ (d.weight t x ν y)⁻¹ :=
    hl.mono fun y hy => inv_nonneg.mpr (div_pos (d.V_pos _ ht _ y hy) hm).le
  have hu := (hi.const_mul 2).add hc
  have hs : Integrable (d.source t x v ν) ν := by
    refine hu.mono' (measurable_const.mul
      ((d.measurable_fibre t x).div_const _).inv).aestronglyMeasurable ?_
    filter_upwards [hpos] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ d.source t x v ν y from mul_nonneg (by positivity) hy)]
    exact scalar_source_bound hh hy ht v
  refine ⟨hs,?_⟩
  have he := integral_mono_ae hs hu (hpos.mono fun y hy => scalar_source_bound hh hy ht v)
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.const_mul 2) hc,integral_const_mul,integral_const,probReal_univ,one_smul] at he
  rw [mul_assoc]
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) _)

end
end LSV.Interval
