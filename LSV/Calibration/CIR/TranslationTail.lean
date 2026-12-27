/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationPlane

/-!
# Uniform integrability of the spatial translations outside price windows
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

variable {η : ℝ}


theorem price_shift_tail (ht : t ∈ Ioc 0 D.T) (hd : d ∈ Icc 0 1) (hη : 0 < η)
    (htail : (U.F.Z.Q t : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal η) :
    (∫ x in (Ioc (-(R+2)) (R+2))ᶜ, U.F.q.q (t,x+d)) ≤ η := by
  let f (x : ℝ) := U.F.q.q (t,x)
  have hi : Integrable f volume := U.F.q.integrable _ ht
  have hp (x : ℝ) : 0 ≤ f x := (U.F.q.positive _ ht _).le
  have hb : (∫ x in (Icc (-R) R)ᶜ, f x) ≤ η := by
    rw [← U.F.q.law _ ht,withDensity_apply _ measurableSet_Icc.compl,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hp)] at htail
    exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp htail
  have hj := hi.indicator (measurableSet_Icc (a := -R) (b := R)).compl
  have hh := (Window.translate hj d)
  rw [← integral_indicator measurableSet_Icc.compl,← hh.2] at hb
  rw [← integral_indicator measurableSet_Ioc.compl]
  refine le_trans (integral_mono ((Window.translate hi d).1.indicator measurableSet_Ioc.compl)
    hh.1 ?_) hb
  intro x
  by_cases hx : x ∈ (Ioc (-(R+2)) (R+2))ᶜ
  · have hy : x+d ∈ (Icc (-R) R)ᶜ := by
      intro h
      exact hx ⟨by linarith [hd.2,h.1],by linarith [hd.1,h.2]⟩
    dsimp only
    rw [indicator_of_mem hx,indicator_of_mem hy]
  rw [indicator_of_notMem hx]
  exact indicator_nonneg (fun _ _ => hp _) _

theorem row_integral (ht : U.GoodTime t) (v : ℝ × ℝ) :
    Integrable (U.rowDistance v t) volume ∧ U.gap v t = ∫ x, U.rowDistance v t x := by
  have hi : Integrable (fun z => |U.planeDensity t (z+v)-U.planeDensity t z|)
      ((volume : Measure ℝ).prod volume) :=
    ((global_spatial_translation_integrable _ ht.plane v).1.sub ht.plane).abs
  have he (x : ℝ) : (∫ y, |U.planeDensity t ((x,y)+v)-U.planeDensity t (x,y)|) =
      U.rowDistance v t x := by
    change (∫ y, |U.planeDensity t (x+v.1,y+v.2)-U.planeDensity t (x,y)|) = _
    simp only [U.plane_row,rowDistance]
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ he),(integral_prod _ hi).trans ?_⟩
  exact integral_congr_ae (ae_of_all _ he)

theorem row_tail (ht : U.GoodTime t) (hd : v.1 ∈ Icc 0 1) (hη : 0 < η)
    (htail : (U.F.Z.Q t : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal η) :
    (∫ x in (Ioc (-(R+2)) (R+2))ᶜ, U.rowDistance v t x) ≤ η+η := by
  have hp : Integrable (U.planeDensity t) ((volume : Measure ℝ).prod volume) := ht.plane
  have hi : ∀ᵐ x ∂volume, Integrable (U.planeRow (t,x)) volume ∧ U.h.Fibre (t,x) := by
    filter_upwards [hp.prod_right_ae,ht.regular] with x hx hz
    simp_rw [U.plane_row] at hx
    exact ⟨hx,hz⟩
  have hj := (measurePreserving_add_right (volume : Measure ℝ) v.1).quasiMeasurePreserving.ae hi
  have hq := U.F.q.integrable _ ht.date
  have hu := (Window.translate hq v.1).1
  refine (integral_mono_ae (U.row_integral ht v).1.integrableOn
    (hu.fun_add hq).integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hi,ae_restrict_of_ae hj] with x hx hx'
    obtain ⟨hv,he⟩ := Window.translate hx'.1 v.2
    refine (integral_mono (hv.sub hx.1).abs (hv.fun_add hx.1) (fun y => ?_)).trans_eq ?_
    · have hn (z : ℝ × ℝ) (y : ℝ) : 0 ≤ U.planeRow z y :=
        indicator_nonneg (fun _ _ => U.h.nonnegative _) _
      exact abs_sub_le_iff.mpr ⟨by linarith [hn (t,x) y],by linarith [hn (t,x+v.1) (y+v.2)]⟩
    rw [integral_add hv hx.1,he,U.row_mass hx.2,U.row_mass hx'.2]
  rw [integral_add hu.integrableOn hq.integrableOn]
  exact add_le_add (U.price_shift_tail ht.date hd hη htail)
    (by simpa only [add_zero] using U.price_shift_tail ht.date (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hη htail)
end Quadratic.Construction
end
end LSV.Calibration.CIR
