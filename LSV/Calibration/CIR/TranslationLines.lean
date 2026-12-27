/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootIncrement
import LSV.Calibration.CIR.TranslationCompare

/-!
# Price sections of the regularized construction on a fixed strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}


open Sequence.Limit (slopeField slopeField_nonneg price_slices)

def lineCost (S : Strip D) (t : ℝ) := ∫ x, U.variationCost (t,x) ∂S.space

def lineWeight (S : Strip D) (r s t : ℝ) := ∫ x, U.translationWeight r s (t,x) ∂S.space

structure OnLine (S : Strip D) (t : ℝ) : Prop where
  time : t ∈ Icc S.δ D.T
  regular : U.h.validLine S (U.energy.G .price) t
  square : Integrable (fun z : ℝ × ℝ => (1:ℝ)*(U.energy.G .price ((t,z.1),z.2))^2)
    (S.space.prod ray)
  derivative : SectionDerivative univ (fun x => U.F.q.q (t,x))
    (fun x => U.F.q.q (t,x)*U.F.q.score (t,x))
  cost : Integrable (fun x => U.variationCost (t,x)) S.space
  good : ∀ᵐ x ∂S.space, U.h.AtPrice (U.energy.G .price) (t,x)

theorem on_lines (hc : Integrable U.variationCost S.area) :
    ∀ᵐ t ∂S.time, U.OnLine S t := by
  have he := U.energy_strip .price
  have hw := ((D.target P).scalar_regular U.F.equation U.F.q).w11
  have hu : S.time ≤ volume.restrict (Icc 0 D.T) :=
    Measure.restrict_mono (Icc_subset_Icc S.start.le le_rfl) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc,he.valid S,price_slices (he.price_square S),
    ae_mono hu hw,hc.prod_right_ae,Measure.ae_ae_of_ae_prod (he.at_price S)]
    with t ht hv hs hp hi ha
  exact ⟨ht,hv,hs,hp.2.2,hi,ha⟩

theorem lineCost_pos (S : Strip D) (t : ℝ) : 0 ≤ U.lineCost S t :=
  integral_nonneg fun _ => (U.cost_pos _).le

theorem lineWeight_bound (hl : U.OnLine S t) (r : ℝ) (_hs : 0 < s)
    (hi : Integrable (fun x => U.translationWeight r s (t,x)) S.space) :
    s*U.lineCost S t ≤ U.lineWeight S r s t := by
  rw [lineCost,← integral_const_mul]
  exact integral_mono (hl.cost.const_mul _) hi fun x =>
    le_add_of_nonneg_left (U.small_pos r (z := (t,x))
      ⟨S.start.trans_le hl.time.1,hl.time.2⟩)

theorem slopeField_le (z : ℝ × ℝ) :
    slopeField (fun _ => 1) (U.energy.G .price) z ≤ U.variationCost z := by
  have he : U.X z = 4*slopeField (fun _ => 1) (U.energy.G .price) z := by
    rw [slopeField,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp [expense,Axis.cost,Mode.w]
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  nlinarith [(U.cost_lower z).1,reg.nonnegative (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)]

theorem line_increment (hl : U.OnLine S t)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K)
    (ax : U.h.AtPrice (U.energy.G .price) (t,x))
    (au : U.h.AtPrice (U.energy.G .price) (t,u))
    (hd : |x-u| ≤ incrementScale r s) :
    Integrable (U.rootGap (t,x) (t,u)) ray ∧
    (∫ y, U.rootGap (t,x) (t,u) y ∂ray) ≤ incrementScale r s*U.lineCost S t := by
  obtain ⟨hi,hb⟩ := hl.regular.increment_cost hx hu ax au
    (a := fun _ => 1) measurable_const (fun _ _ => zero_le_one) hl.square
  unfold Sequence.Limit.increment at hi
  simp only [Sequence.Limit.increment,one_mul] at hi hb
  refine ⟨hi,hb.trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (U.lineCost_pos S t))
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hj : Integrable (fun v => slopeField (fun _ => 1) (U.energy.G .price) (t,v))
      S.space := hl.square.integral_prod_left
  apply le_trans _ (integral_mono hj hl.cost (fun x => U.slopeField_le (t,x)))
  exact setIntegral_mono_set hj (ae_of_all _ fun _ =>
    slopeField_nonneg (fun _ _ => zero_le_one) _ _) (ae_of_all _ (uIcc_subset_Icc hx hu))
theorem line_gap (hl : U.OnLine S t) (hr : 0 < r) (hs : 0 < s)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K)
    (ax : U.h.AtPrice (U.energy.G .price) (t,x))
    (au : U.h.AtPrice (U.energy.G .price) (t,u))
    (hd : |x-u| ≤ incrementScale r s) :
    U.conditionalGap (t,x) (t,u) ≤
      2*(U.translationWeight r s (t,x)+U.translationWeight r s (t,u)+s*U.lineCost S t) := by
  rcases le_total (U.M (t,x)) (U.M (t,u)) with hc|hc
  · obtain ⟨hi,hb⟩ := U.line_increment hl hx hu ax au hd
    exact U.ordered_gap ax.fibre au.fibre hr hs hc hi hb (U.lineCost_pos S t)
  rw [abs_sub_comm] at hd
  obtain ⟨hi,hb⟩ := U.line_increment hl hu hx au ax hd
  have he : U.conditionalGap (t,x) (t,u) = U.conditionalGap (t,u) (t,x) :=
    integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
  rw [he,add_comm (U.translationWeight r s (t,x))]
  exact U.ordered_gap au.fibre ax.fibre hr hs hc hi hb (U.lineCost_pos S t)

theorem row_comparison (hz : U.h.Fibre z) (hv : U.h.Fibre v) (hb : U.F.q.q z ≤ B) :
    (∫ y, |U.planeRow v y-U.planeRow z y|) ≤
      |U.F.q.q v-U.F.q.q z|+B*U.conditionalGap z v := by
  have he : (∫ y, |U.planeRow v y-U.planeRow z y|) =
      ∫ y, |U.F.q.q v*U.h.conditional (v,y)-U.F.q.q z*U.h.conditional (z,y)| ∂ray := by
    rw [ray,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    by_cases h : y ∈ Ioi (0:ℝ) <;> simp [U.planeRow_eq hz,U.planeRow_eq hv,h]
  rw [he]
  have hi := hv.density.const_mul |U.F.q.q v-U.F.q.q z|
  have hj := (hz.density.sub hv.density).abs.const_mul B
  refine (integral_mono (((hv.density.const_mul _).sub
    (hz.density.const_mul _)).abs) (hi.fun_add hj) ?_).trans_eq ?_
  · intro y
    simp only [Pi.sub_apply]
    rw [show U.F.q.q v*U.h.conditional (v,y)-U.F.q.q z*U.h.conditional (z,y) =
      (U.F.q.q v-U.F.q.q z)*U.h.conditional (v,y) -
      U.F.q.q z*(U.h.conditional (z,y)-U.h.conditional (v,y)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hv.nonnegative y),abs_of_pos hz.positive]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,hv.mass,mul_one]
  rfl

end Quadratic.Construction
end
end LSV.Calibration.CIR
