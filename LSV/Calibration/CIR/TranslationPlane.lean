/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationWindow

/-!
# Joint density and translation distance on a full set of times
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

variable {R : ℝ}


def planeDensity (s : ℝ) (z : ℝ × ℝ) := (D.model P).extended U.h.p (s,z)

theorem plane_row (t x y : ℝ) : U.planeDensity t (x,y) = U.planeRow (t,x) y := by
  by_cases hy : y ∈ Ioi (0:ℝ)
  · have hb : (x,y) ∈ (D.model P).band := ⟨mem_univ _,hy⟩
    rw [planeDensity,Model.extended,indicator_of_mem hb,planeRow,indicator_of_mem hy]
    rfl
  have hb : (x,y) ∉ (D.model P).band := fun h => hy h.2
  rw [planeDensity,Model.extended,indicator_of_notMem hb,planeRow,indicator_of_notMem hy]

structure GoodTime (t : ℝ) : Prop where
  date : t ∈ Ioc 0 D.T
  plane : Integrable (U.planeDensity t) volume
  regular : ∀ᵐ x ∂volume, U.h.Fibre (t,x)

theorem good_times : ∀ᵐ t ∂(D.model P).clock, U.GoodTime t := by
  have hh := U.h.fibres
  rw [Model.base_eq] at hh
  filter_upwards [(D.model P).ae_clock,((D.model P).extended_integrable U.h.density.1).prod_right_ae,
    Measure.ae_ae_of_ae_prod hh] with t ht hi hv
  exact ⟨ht,hi,hv⟩

theorem row_mass (hz : U.h.Fibre z) : (∫ y, U.planeRow z y) = U.F.q.q z := by
  simp_rw [U.planeRow_eq hz]
  rw [integral_const_mul,integral_indicator measurableSet_Ioi]
  exact (congrArg (U.F.q.q z * ·) hz.mass).trans (mul_one _)

theorem plane_mass (ht : U.GoodTime t) : (∫ z, U.planeDensity t z) ≤ 1 := by
  apply le_of_eq
  rw [← U.F.q.mass _ ht.date]
  have hi : Integrable (U.planeDensity t) ((volume : Measure ℝ).prod volume) := ht.plane
  refine (integral_prod _ hi).trans ?_
  simp_rw [U.plane_row]
  apply integral_congr_ae
  filter_upwards [ht.regular] with x hx using U.row_mass hx

def gap (v : ℝ × ℝ) (s : ℝ) :=
  ∫ z, |U.planeDensity s (z+v) - U.planeDensity s z|

theorem gap_measurable : Measurable (Function.uncurry (U.gap)) := by
  let g (w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) :=
    |U.planeDensity w.1.2 (w.2+w.1.1) - U.planeDensity w.1.2 w.2|
  have hm := (D.model P).extended_measurable U.h.measurable
  have hg : Measurable g := by
    have ht : Measurable (fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => w.1.2) :=
      measurable_snd.comp measurable_fst
    exact continuous_abs.measurable.comp ((hm.comp (ht.prodMk
      (measurable_snd.add (measurable_fst.comp measurable_fst)))).sub
        (hm.comp (ht.prodMk measurable_snd)))
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem gap_bounds (v : ℝ × ℝ) (ht : U.GoodTime t) :
    U.gap v t ∈ Icc 0 2 := by
  let p := U.planeDensity t
  have hp := ht.plane
  have hn (z) : 0 ≤ p z := (D.model P).extended_nonnegative U.h.nonnegative _
  obtain ⟨hi,he⟩ := global_spatial_translation_integrable p hp v
  refine ⟨integral_nonneg (fun _ => abs_nonneg _),
    (integral_mono (hi.sub hp).abs (hi.fun_add hp) (fun z => ?_)).trans ?_⟩
  · exact abs_sub_le_iff.mpr ⟨by linarith [hn z],by linarith [hn (z+v)]⟩
  rw [integral_add hi hp,he]
  exact (add_le_add (U.plane_mass ht) (U.plane_mass ht)).trans_eq (by norm_num)

theorem gap_neg (v : ℝ × ℝ) (ht : U.GoodTime t) : U.gap (-v) t = U.gap v t := by
  have hp := ht.plane
  have hi := ((global_spatial_translation_integrable _ hp (-v)).1.sub hp).abs
  refine (global_spatial_translation_integrable _ hi v).2.symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Pi.sub_apply,add_neg_cancel_right]
    exact abs_sub_comm _ _)

theorem gap_subadd (u v : ℝ × ℝ) (ht : U.GoodTime t) :
    U.gap (u+v) t ≤ U.gap u t + U.gap v t := by
  have hp := ht.plane
  have hi (w) := ((global_spatial_translation_integrable _ hp w).1.sub hp).abs
  obtain ⟨hj,he⟩ := global_spatial_translation_integrable _ (hi u) v
  refine (integral_mono (hi (u+v)) (hj.fun_add (hi v)) (fun z => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply,add_comm u v,← add_assoc]
    exact abs_sub_le _ _ _
  rw [integral_add hj (hi v),he]
  rfl

theorem gap_coordinates (v : ℝ × ℝ) (ht : U.GoodTime t) :
    U.gap v t ≤ U.gap (|v.1|,0) t + U.gap (0,|v.2|) t := by
  have hh := U.gap_subadd (v.1,0) (0,v.2) ht
  simp only [Prod.mk_add_mk,zero_add,add_zero,Prod.mk.eta] at hh
  refine hh.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rcases le_total 0 v.1 with h|h
    · rw [abs_of_nonneg h]
    simpa only [abs_of_nonpos h,Prod.neg_mk,neg_zero] using (U.gap_neg (v.1,0) ht).symm
  · rcases le_total 0 v.2 with h|h
    · rw [abs_of_nonneg h]
    simpa only [abs_of_nonpos h,Prod.neg_mk,neg_zero] using (U.gap_neg (0,v.2) ht).symm

end Quadratic.Construction
end
end LSV.Calibration.CIR
