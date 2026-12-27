/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveProbes
import LSV.Calibration.CIR.Slicing

/-!
# Local integrability and absolutely continuous sections of both limiting roots
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Curve
variable {F} (L : F.Curve)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}


abbrev root (L : F.Curve) (i : Axis) := i.root P F.q.q L.p

theorem root_measurable (i : Axis) : Measurable (L.root i) := by
  apply Measurable.sqrt
  apply Measurable.div _ (i.base_measurable P F.q.measurable)
  cases i
  · have hm : Measurable (Physical.marginal L.p) :=
      L.measurable.stronglyMeasurable.integral_prod_right'.measurable
    have hv : Measurable (Physical.first L.p) :=
      (measurable_snd.mul L.measurable).stronglyMeasurable.integral_prod_right'.measurable
    exact (measurable_snd.mul L.measurable).div ((hv.div hm).comp measurable_fst)
  exact L.measurable

theorem root_box (i : Axis) (hr : 0 < r) (ht : r ≤ D.T) (hR : r ≤ R) :
    IntegrableOn (L.root i) (D.box r R) (D.model P).cylinder := by
  have hm := (D.box_compact r R).measurableSet
  have hi : Interior D ((D.box r R).indicator (fun _ => (1:ℝ))) := by
    refine ⟨measurable_const.indicator hm,⟨1,fun z => ?_⟩,r,R,hr,ht,hR,support_indicator_subset ..⟩
    by_cases hz : z ∈ D.box r R <;> simp [hz]
  rw [← integrable_indicator_iff hm]
  refine (L.root_test i hi).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ D.box r R <;> simp [hz,root]

structure Energy (L : F.Curve) (i : Axis) (m : Mode) (G : Cylinder → ℝ) : Prop where
  weak : i.Weak D P (L.root i) G
  bound : ∀ δ > (0:ℝ), IntegrableOn (fun z => F.q.q z.1*(4*i.cost P m z.2)*G z^2)
      {z : Cylinder | δ ≤ z.1.1} (D.model P).cylinder

theorem energy_fields (h : StripEnergy D P F.q.q L.p m) (i : Axis) :
    ∃ G, L.Energy i m G := by
  obtain ⟨g,hw,hi⟩ := h i
  exact ⟨g,hw,hi⟩

namespace Energy
variable {L} (h : L.Energy i m G)
include h

theorem on_box (hr : 0 < r) (ht : r ≤ D.T) (hR : r ≤ R) :
    IntegrableOn G (D.box r R) (D.model P).cylinder := by
  let a := fun z : Cylinder => F.q.q z.1 * (4*i.cost P m z.2)
  have hc : ContinuousOn a (D.box r R) := by
    have hw : ContinuousOn (fun z : Cylinder => m.w z.2) (D.box r R) := by
      apply ContinuousOn.comp (s := D.box r R) (t := Ioi (0:ℝ)) _ continuous_snd.continuousOn
        (fun z hz => hr.trans_le hz.2.1)
      exact fun y hy => (m.derivative hy).continuousAt.continuousWithinAt
    apply (F.price_continuous r R hr).mul
    apply continuousOn_const.mul
    cases i
    · exact hw
    exact hw.mul (Sequence.power_continuous D r R hr _)
  have hk := D.box_compact r R
  have hn : (D.box r R).Nonempty :=
    ⟨((r,R),r),⟨⟨le_rfl,ht⟩,⟨by linarith,le_rfl⟩⟩,le_rfl,hR⟩
  obtain ⟨z,hz,hb⟩ := hk.exists_isMinOn hn hc
  have hp : 0 < a z := mul_pos
    (F.q.positive _ ⟨hr.trans_le hz.1.1.1,hz.1.1.2⟩ _)
    (mul_pos (by norm_num) (i.cost_pos P m (hr.trans_le hz.2.1)))
  have hi := (h.bound r hr).mono_set (show D.box r R ⊆ {w | r ≤ w.1.1} from fun _ hw => hw.1.1.1)
  have hfin : (D.model P).cylinder (D.box r R) < ∞ := by
    unfold Model.cylinder Model.base Model.factor
    rw [Measure.prod_restrict]
    exact lt_of_le_of_lt (Measure.restrict_le_self _) hk.measure_lt_top
  have hc' : IntegrableOn (fun _ => (1:ℝ)) (D.box r R) (D.model P).cylinder :=
    integrableOn_const hfin.ne
  refine (hc'.add (hi.div_const (a z))).mono' h.weak.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with w hw
  change ‖G w‖ ≤ 1 + a w*G w^2/a z
  have hv : G w^2 ≤ a w*G w^2/a z := (le_div_iff₀ hp).2
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hb hw) (sq_nonneg _)))
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (G w),sq_nonneg (|G w|-1)]

theorem regular (hr : 0 < r) (ht : r ≤ D.T) (hl : r < 1) (hR : 2 < R) :
    ∀ᵐ b ∂(i.outer D P).restrict (i.panel D r R),
      Line.Regular (i.sectionAt (L.root i) b) (i.sectionAt G b) (i.left r R) R :=
  h.weak.regular hr ht hl hR (L.root_box i hr ht (by linarith)) (h.on_box hr ht (by linarith))

end Energy

end Curve

end Reference

end
end LSV.Calibration.CIR
