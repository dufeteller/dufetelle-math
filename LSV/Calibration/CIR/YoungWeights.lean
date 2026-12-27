/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungRigidity

/-!
# Extension of (38) to integrable weights on the common base
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


theorem by_approximation {u : ℕ → ℝ} {a : ℝ} (h : ∀ ε > (0:ℝ),
    ∃ (v : ℕ → ℝ) (b : ℝ), Tendsto v atTop (𝓝 b) ∧ dist a b ≤ ε ∧
      ∀ᶠ n in atTop, dist (u n) (v n) ≤ ε) : Tendsto u atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨v,b,hv,hb,he⟩ := h (ε/3) (by positivity)
  filter_upwards [he,Metric.tendsto_nhds.mp hv (ε/3) (by positivity)] with n hn hn'
  rw [dist_comm a b] at hb
  linarith [dist_triangle (u n) (v n) a, dist_triangle (v n) b a]

theorem weight_change {β : Measure (ℝ × ℝ)} {w v f : ℝ × ℝ → ℝ}
    (hw : Integrable w β) (hv : Integrable v β) (hm : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ C) :
    dist (∫ z, w z*f z ∂β) (∫ z, v z*f z ∂β) ≤ (∫ z, ‖w z-v z‖ ∂β)*C := by
  have hg := ae_of_all β hb
  have ha := hm.aestronglyMeasurable (μ := β)
  rw [dist_eq_norm,← integral_sub (hw.mul_bdd ha hg) (hv.mul_bdd ha hg),
    ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((hw.mul_bdd ha hg).sub (hv.mul_bdd ha hg)).norm ((hw.sub hv).norm.mul_const C) ?_)
  intro z
  change ‖w z*f z - v z*f z‖ ≤ ‖w z-v z‖*C
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

abbrev observation (n : ℕ) := (F (L.σ n)).sample
def average (g : Sample → ℝ) (z : ℝ × ℝ) := ∫ a, g a ∂L.Y z

def Weak (g : Sample → ℝ) := ∀ w : ℝ × ℝ → ℝ, Integrable w (base D P μ) →
  Tendsto (fun n => ∫ z, w z*g (L.observation n z) ∂base D P μ) atTop
    (𝓝 (∫ z, w z*L.average g z ∂base D P μ))

theorem average_meas {g : Sample → ℝ} (hm : Measurable g) : Measurable (L.average g) :=
  hm.stronglyMeasurable.integral_kernel.measurable

theorem average_bound {g : Sample → ℝ} (hb : ∀ a, ‖g a‖ ≤ C) (z : ℝ × ℝ) :
    ‖L.average g z‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans (by simp)

theorem weighted (g : BoundedContinuousFunction Sample ℝ) : L.Weak g := by
  intro w hw
  refine by_approximation fun ε hε => ?_
  obtain ⟨v,hv,hv'⟩ := hw.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/(‖g‖+1) by positivity)
  have he : (∫ z, ‖w z-v z‖ ∂base D P μ)*‖g‖ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖g‖ ≤ ‖g‖+1)
      (by positivity : 0 ≤ ε/(‖g‖+1))).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hi := L.equation_thirty_eight (product v g)
  refine ⟨_,_,hi,?_,Eventually.of_forall fun n => ?_⟩
  · have hh : (∫ p, product v g p ∂L.mix) = ∫ z, v z*L.average g z ∂base D P μ := by
      rw [Measure.integral_compProd ((product v g).integrable L.mix)]
      exact integral_congr_ae (ae_of_all _ fun z => integral_const_mul (v z) g)
    rw [hh]
    exact (weight_change hw hv' (L.average_meas g.continuous.measurable)
      (L.average_bound g.norm_coe_le_norm)).trans he
  exact (weight_change hw hv' (g.continuous.measurable.comp (F (L.σ n)).sample_meas)
    (fun z => g.norm_coe_le_norm _)).trans he

end Young

end FirstMoment

end
end LSV.Calibration.CIR
