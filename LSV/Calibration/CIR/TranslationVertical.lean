/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationCost

/-!
# Translation in the factor including the singular boundary layer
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


def planeRow (z : ℝ × ℝ) := (Ioi (0:ℝ)).indicator (fun y => U.h.p (z,y))

theorem planeRow_eq (hz : U.h.Fibre z) (y : ℝ) :
    U.planeRow z y = U.F.q.q z *
      (Ioi (0:ℝ)).indicator (fun v => U.h.conditional (z,v)) y := by
  by_cases hy : y ∈ Ioi (0:ℝ)
  · simp only [planeRow,indicator_of_mem hy,Sequence.Limit.conditional]
    exact (mul_div_cancel₀ _ hz.positive.ne').symm
  simp [planeRow,hy]

theorem vertical_row (hr : 0 < r) (_hs : 0 < s) (hd : d ∈ Icc 0 (r*s)) :
    ∀ᵐ z ∂(D.model P).base,
      (∫ y, |U.planeRow z (y+d)-U.planeRow z y|) ≤ 2*U.F.q.q z*U.translationWeight r s z := by
  filter_upwards [U.profiles,U.h.fibres] with z hq hz
  obtain ⟨Q,he,hm,hi⟩ := hq
  have ha : U.planeRow z =ᵐ[volume] (fun y => U.F.q.q z*Q.extension y) := by
    have hu := (ae_restrict_iff' measurableSet_Ioi).mp he
    filter_upwards [hu] with y hy
    rw [U.planeRow_eq hz]
    by_cases h : y ∈ Ioi (0:ℝ) <;> simp [Profile.extension,h,hy]
  have hb : (∫ y, (Iio r).indicator Q.extension y) = U.smallMass r z := by
    rw [smallMass,ray,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp he] with y hy
    by_cases h : y ∈ Ioi (0:ℝ) <;> by_cases hw : y ∈ Iio r <;>
      simp [Profile.extension,h,hw,hy]
  have ht := (measurePreserving_add_right (volume : Measure ℝ) d).quasiMeasurePreserving.ae ha
  have hh : (∫ y, |U.planeRow z (y+d)-U.planeRow z y|) =
      U.F.q.q z * (∫ y, |Q.extension (y+d)-Q.extension y|) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht,ha] with y hy hy'
    change U.planeRow z (y+d) = U.F.q.q z*Q.extension (y+d) at hy
    rw [hy,hy',← mul_sub,abs_mul,abs_of_pos hz.positive]
  have hc := Q.factor_distance hr hd.1
  rw [hb,hm,hi,← mul_assoc r⁻¹] at hc
  have hj : r⁻¹*d ≤ s := (inv_mul_le_iff₀ hr).mpr hd.2
  have hk : r⁻¹*d*((|P.ν-1|+1)+U.M z+U.I z) ≤ s*U.variationCost z :=
    (mul_le_mul_of_nonneg_left (U.cost_lower z).2 (mul_nonneg (by positivity) hd.1)).trans
      (mul_le_mul_of_nonneg_right hj (U.cost_pos z).le)
  rw [hh,mul_comm 2 (U.F.q.q z),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hk) (by norm_num))) hz.positive.le
end Quadratic.Construction
end
end LSV.Calibration.CIR
