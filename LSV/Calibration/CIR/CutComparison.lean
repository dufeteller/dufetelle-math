/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CutProduct

/-!
# From scalar compensated costs to the two-driver comparison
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


def slopeBudget (P : Parameters) (S : Strip D) (B r : ℝ) (W : ℝ × ℝ → ℝ) :=
  1 + 6*B*((∫ z, W z ∂S.area) + S.area.real univ * overhead P r)

def SmallCuts (L : F.Limit) (S : Strip D) : Prop :=
  ∀ B ≥ 0, ∀ ε > 0, ∃ r > 0, ∃ W, L.Control S r W ∧
    3*B*(∫ z, L.lossDensity r z ∂S.area) * slopeBudget P S B r W ≤ ε

theorem Control.budget_nonneg (h : L.Control S r W) (hb : 0 ≤ B) (hr : 0 < r) :
    0 ≤ slopeBudget P S B r W := by
  have hh := integral_nonneg (f := W) (μ := S.area) h.positive
  have := overhead_pos P hr
  unfold slopeBudget
  positivity

theorem SmallCuts.approximation (h : L.SmallCuts S) (hr : D.Spatial K) (c : Convention D) :
    L.Approximation c S := by
  obtain ⟨B,hb⟩ := bounded_row hr c S
  have hp := hb.positive
  intro ε he
  obtain ⟨r,h₁,W,hw,hc⟩ := h B hp ε he
  have ho := overhead_pos P h₁
  let E (z : ℝ × ℝ) := 3*B*L.defect r z
  let V (z : ℝ × ℝ) := 6*B*(W z+overhead P r)
  have heq : (fun z => E z * (F.q.q z * mean L.p z)) = (fun z => 3*B*L.lossDensity r z) :=
    funext fun _ => mul_assoc ..
  refine ⟨E,V,measurable_const.mul (L.defect_measurable r),
    measurable_const.mul (hw.measurable.add measurable_const),
    fun _ => mul_nonneg (by positivity) (sq_nonneg _),
    fun z => mul_nonneg (by positivity) (add_nonneg (hw.positive z) ho.le),?_,
    (hw.integrable.add (integrable_const _)).const_mul _,?_,?_⟩
  · rw [heq]
    exact (L.loss_integrable S r).const_mul _
  · rw [heq,integral_const_mul]
    unfold V
    rw [integral_const_mul,integral_add hw.integrable (integrable_const _),
      integral_const,smul_eq_mul]
    exact hc
  obtain ⟨R,ha,hd⟩ := hw.motion
  refine ⟨fun z => R z ∧ L.Fibre z ∧ Integrable (fun v => W (z.1,v)) S.space,
    ha.and (Eventually.and (ae_mono (S.le_base P) L.fibres)
      (Measure.quasiMeasurePreserving_fst.ae hw.integrable.prod_right_ae)),?_⟩
  intro t x u y hx hu ax au hy _
  rw [L.gap_eq c _ _ _ hy.le]
  apply mul_le_mul_of_nonneg_left _ hy.le
  refine (Strip.split _ _ (L.cut r (t,x) • prefactor c (t,x))
    (L.cut r (t,u) • prefactor c (t,u))).trans ?_
  have h₂ := hb.motion h₁ hx hu au.2.1 ax.2.2 (hd t x u hx hu ax.1 au.1)
  unfold E V
  rw [Strip.line_scale]
  linarith only [hb.endpoint L r hx,hb.endpoint L r hu,h₂]
end Limit

end Sequence

end
end LSV.Calibration.CIR
