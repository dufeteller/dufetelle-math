/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedCriteria
import LSV.Calibration.CIR.PowerCancellation

/-!
# The sufficient boundary profile condition after Theorem 3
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


def relative (L : F.Limit) (z : ℝ × ℝ) (y : ℝ) := L.conditional (z,y)/y^(P.ν-1)

/-- The trace value is allowed to vary freely with the section. -/
def BoundaryProfile (L : F.Limit) (S : Strip D) : Prop :=
  ∃ (s γ : ℝ) (A : ℝ × ℝ → ℝ), 0 < s ∧ 1 ≤ P.ν+γ ∧
    Integrable (fun z => F.q.q z*A z^2) S.area ∧
    ∀ᵐ z ∂S.area, 0 ≤ A z ∧ ∃ v : ℝ, ∀ᵐ y ∂ray,
      y < s → |L.relative z y-v| ≤ A z*y^γ

theorem Fibre.profile_residual (h : L.Fibre z) {s γ v : ℝ} (hg : 1 ≤ P.ν+γ)
    (hv : ∀ᵐ y ∂ray, y < s → |L.relative z y-v| ≤ C*y^γ)
    (hr : 0 < r) (hs : 2*r < s) :
    |L.residual r z| ≤ (1+bonus P.ν)*C*((2*r)^(P.ν+γ)/(P.ν+γ)) := by
  obtain ⟨hi,he⟩ := power_cancellation P.positive hr
  obtain ⟨hj,hj'⟩ := leading_integral (show 0 < P.ν+γ by linarith) (show 0 < 2*r by positivity)
  have hh := h.density.sub (h.retention r).1
  let f (y : ℝ) := L.conditional (z,y) - chi P.ν r y * L.conditional (z,y)
  let g (y : ℝ) := (1-chi P.ν r y)*y^(P.ν-1)
  have hf : Integrable f ray := hh
  have h₁ : L.residual r z = ∫ y, f y - g y*v ∂ray := by
    rw [integral_sub hf (hi.mul_const v),integral_mul_const]
    unfold f
    rw [integral_sub h.density (h.retention r).1,he,h.mass,zero_mul,sub_zero,residual]
  rw [h₁,← hj']
  refine (abs_integral_le_integral_abs ..).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hf.sub (hi.mul_const v)).abs (hj.const_mul _) ?_
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioi] with y hy hp
  have hp' : 0 < y := hp
  by_cases ha : y ≤ 2*r
  · have hb := hy (ha.trans_lt hs)
    have ht : f y - g y*v = (1-chi P.ν r y)*y^(P.ν-1)*(L.relative z y-v) := by
      have hh' : 0 < y^(P.ν-1) := by positivity
      unfold f g relative
      field_simp
    obtain ⟨hl,hu⟩ := chi_bounds P.positive r y
    have hu' : |1-chi P.ν r y| ≤ 1+bonus P.ν :=
      abs_le.mpr ⟨by linarith,by linarith [bonus_pos P.positive]⟩
    simp only [ht,abs_mul,abs_of_pos (show 0 < y^(P.ν-1) by positivity),
      leading,indicator_of_mem (mem_Iic.mpr ha)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hu' (by positivity)) hb (abs_nonneg _)
      (by have := bonus_pos P.positive; positivity)).trans_eq ?_
    rw [show P.ν+γ-1 = (P.ν-1)+γ by ring,rpow_add hp']
    ring
  simp [f,g,leading,chi,ha,show ¬y ≤ r by linarith]

theorem BoundaryProfile.compensation (h : L.BoundaryProfile S) :
    L.MassCompensation S := by
  obtain ⟨s,γ,A,hs,hg,hi,hh⟩ := h
  have ht : Tendsto radius atTop (𝓝 0) := by
    unfold radius
    simpa only [zero_pow (by decide : 3 ≠ 0)] using step_limit.pow 3
  let k := 2*(1+bonus P.ν)
  refine ⟨(∫ z, F.q.q z*A z^2 ∂S.area) * k^2,radius,
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => radius_pos n⟩,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hs)),ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hn'
  have hr := radius_pos n
  have hu : ∀ᵐ z ∂S.area, F.q.q z * L.residual (radius n) z^2 ∈
      Icc 0 (F.q.q z * A z^2 * (k^2 * radius n^2)) := by
    filter_upwards [hh,ae_mono (S.le_base P) L.fibres] with z hz hf
    obtain ⟨ha,v,hv⟩ := hz
    have hu := hf.profile_residual hg hv hr (by linarith : 2*radius n < s)
    have hb := bonus_pos P.positive
    have hp := hf.positive
    have h₁ : (2*radius n)^(P.ν+γ)/(P.ν+γ) ≤ 2*radius n := by
      rw [div_le_iff₀ (by linarith : 0 < P.ν+γ)]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hg)
      exact (rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hg).trans_eq (rpow_one _)
    have h₂ : |L.residual (radius n) z| ≤ A z*k*radius n :=
      (hu.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq (by unfold k; ring)
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h₂.trans (le_abs_self _))) hp.le).trans_eq
      (by ring)
  have hj := hi.mul_const (k^2 * radius n^2)
  have hm := (F.q.measurable.mul ((L.residual_measurable (radius n)).pow_const 2))
  have hl := hj.mono' hm.aestronglyMeasurable (hu.mono fun _ hz =>
    (Real.norm_of_nonneg hz.1).trans_le hz.2)
  exact (integral_mono_ae hl hj (hu.mono fun _ hz => hz.2)).trans_eq
    ((integral_mul_const _ _).trans (mul_assoc ..).symm)

end Limit

end Sequence

end
end LSV.Calibration.CIR
