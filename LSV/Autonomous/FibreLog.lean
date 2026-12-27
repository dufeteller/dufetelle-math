/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.GeneralTheorem

/-!
# Logarithmic derivative of the normalizer at finite rank
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

theorem SectionDerivative.log_of_lower {f F : ℝ → ℝ}
    (h : SectionDerivative univ f F) {c : ℝ} (hc : 0 < c) (hl : ∀ x, c ≤ f x) :
    SectionDerivative univ (fun x => log (f x)) (fun x => F x / f x) := by
  obtain ⟨v,hv,hv',hk,hd⟩ := h.line
  have hmax : (fun x => max c (v x)) = v := by
    apply Measure.eq_of_ae_eq (μ := volume) _ (continuous_const.max hv') hv'
    filter_upwards [hv] with x hx
    exact max_eq_right (hx.symm ▸ hl x)
  have hlo (x : ℝ) : c ≤ v x := max_eq_right_iff.mp (congrFun hmax x)
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨fun x => log (v x),hv.mono (fun _ hx => congrArg log hx),fun a b => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (hk a b).exists_bound
    have hm : ContDiffOn ℝ 1 log (Icc c K) :=
      contDiffOn_id.log fun _ hx => (hc.trans_le hx.1).ne'
    obtain ⟨L,hL⟩ := hm.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    exact hL.comp_absolutelyContinuousOnInterval
      (fun x hx => ⟨hlo x,(le_abs_self _).trans (hK x hx)⟩) (hk a b)
  filter_upwards [hv,hd] with x he hh
  rw [← he]
  exact hh.log (hc.trans_le (hlo x)).ne'

namespace Family
variable (F : Family P ι) (φ : ι → PlaneTest d)
  (hφ : F.test = fun i => (φ i).bounded) (v : ι → ℝ)

def logMean (x : ℝ) := log (d.mean F.t x (F.fibre v x).law)

def logSlope (D : Directions d) (x : ℝ) :=
  F.tiltedMean v (D.rawSlope F.t (plane_potentialTest φ v F.scale)) x - F.plane_firstMean φ v x

include hφ in
theorem log_section (h : B.PriceTime F.t) :
    SectionDerivative univ (F.logMean v) (F.logSlope φ v D) := by
  let m := F.fibre 0 0
  let z := plane_potentialTest φ v F.scale
  obtain ⟨c,hc,hl⟩ := m.rawWeight_lower B z
  have hraw := (m.raw_sections h z).1.log_of_lower hc hl
  have hnorm : SectionDerivative univ (fun x => log (F.relativePartition v x))
      (F.plane_firstMean φ v) := by
    have hc : ContDiff ℝ 1 (F.relativePartition v) := by
      rw [show F.relativePartition v = _ from funext (F.plane_relative_formula φ hφ v)]
      exact ((projectTest_smooth _ _).add contDiff_const).of_le (by simp)
    apply SectionDerivative.smooth_line (hc.log (fun x => (F.relative_positive v x).ne'))
    intro x
    have ht := (F.plane_relative_dx φ hφ v x).log (F.relative_positive v x).ne'
    rwa [mul_div_cancel_left₀ _ (F.relative_positive v x).ne'] at ht
  apply (hraw.sub hnorm).replace
  · refine ae_of_all _ fun x => ?_
    have hp : 0 < d.mean F.t x (F.fibre v x).law := ((F.fibre v x).calibrated B x).2.1
    dsimp only
    rw [show m.rawMass z x = _ from F.plane_raw_mass_eq φ hφ v x,
      log_mul (F.relative_positive v x).ne' hp.ne',add_sub_cancel_left]
    rfl
  · refine ae_of_all _ fun x => ?_
    dsimp only
    rw [show m.rawMean z (D.rawSlope m.t z) x = _ from
      F.plane_raw_mean_eq φ hφ v B (D.rawSlope F.t z) x,
      mul_div_cancel_left₀ _ (show (F.fibre 0 0).rawMass (plane_potentialTest φ v F.scale) x ≠ 0 from (hc.trans_le (hl x)).ne')]
    rfl

theorem logSlope_eq {x : ℝ} (h : B.Good F.t x) :
    F.logSlope φ v D x =
    (∫ y, d.weight F.t x (F.fibre v x).law y * D.l (F.t,x,y) ∂(F.fibre v x).law) +
      F.plane_shift φ v x := by
  let m := F.fibre v x
  have hw : P.Slow F.t (d.weight F.t x m.law) := m.weight_slow B x
  unfold logSlope tiltedMean Directions.rawSlope
  simp only [mul_add]
  rw [integral_add (m.integrable_slow (hw.mul (h.growth F.ht).2.2.1))
    (m.integrable_slow (hw.mul (Potential.Slow.test P F.ht _ x))),add_sub_assoc]
  rfl

end Family

end
end LSV.Interval
