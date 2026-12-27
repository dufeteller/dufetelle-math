/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalMotion

/-!
# Theorem 3 with a choice of condition on each strip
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


theorem critical_loss_bound (hh : ∀ᵐ z ∂S.area, L.Critical C z) :
    ∃ A : ℝ, ∀ n > 0, (∫ z, L.lossDensity (radius n) z ∂S.area) ≤ A*step n^4 := by
  obtain ⟨l,b,_,_,hq⟩ := S.prices F
  refine ⟨S.area.real univ*b*(massConstant P C)^2,fun n hn => ?_⟩
  refine (integral_mono_ae (L.loss_integrable S (radius n))
    (integrable_const (b*(massConstant P C * step n^2)^2)) ?_).trans_eq ?_
  · filter_upwards [hh,S.ae] with z hz hs
    exact (hz.loss hn).trans (mul_le_mul_of_nonneg_right (hq z hs).2 (sq_nonneg _))
  rw [integral_const,smul_eq_mul]
  ring

theorem ConditionalDecay.small_cuts (h : L.ConditionalDecay S) (hg : L.Energy .price .weighted G) :
    L.SmallCuts S := by
  obtain ⟨C,hc,hh⟩ := h.critical
  obtain ⟨A,ha⟩ := critical_loss_bound hh
  intro B hb ε he
  have ht := (hg.critical_decay S B C).const_mul (3*B*A)
  rw [mul_zero] at ht
  obtain ⟨n,hn,hs,hp⟩ := ((eventually_gt_atTop 0).and
    ((half_retained P C).and (ht.eventually (gt_mem_nhds he)))).exists
  have hw := hg.critical_control hc hh hn hs
  refine ⟨radius n,radius_pos n,_,hw,?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha n hn)
    (by positivity : 0 ≤ 3*B)) (hw.budget_nonneg hb (radius_pos n))).trans ?_
  refine le_trans (le_of_eq ?_) (le_of_lt hp)
  ring

open LSV.Interval.Clock
theorem WeakSolution.strong_weighted.{u} {Q : ProbabilityMeasure (Paths D.T)}
    (hs : L.WeakSolution Q) (hr : D.Spatial K) (he : StripEnergy D P F.q.q L.p .weighted)
    (hc : ∀ S : Strip D, L.MassCompensation S ∨ L.ConditionalDecay S) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c := by
  obtain ⟨G,hg⟩ := L.energy_fields he .price
  refine hs.of_small_cuts hr ?_ c
  intro S
  rcases hc S with h|h
  · exact h.small_cuts hg
  exact h.small_cuts hg
end Limit

end Sequence

end
end LSV.Calibration.CIR
