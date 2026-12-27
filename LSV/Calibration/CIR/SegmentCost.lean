/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Approximation

/-!
# Absolute continuity and the squared derivative estimate of Lemma 5
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Strip
variable (S : Strip D)


variable {S}

theorem segment_cost {f g : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval f (-S.K) S.K)
    (hd : deriv f =ᵐ[S.space] g)
    (hi : Integrable (fun x => g x^2) S.space)
    {x z : ℝ} (hx : x ∈ Icc (-S.K) S.K) (hz : z ∈ Icc (-S.K) S.K) :
    (f x-f z)^2 ≤ |x-z| * ∫ u in uIcc x z, g u^2 := by
  have hh {a b : ℝ} (ha : a ∈ Icc (-S.K) S.K) (hb : b ∈ Icc (-S.K) S.K) (hle : a ≤ b) :
      (f a-f b)^2 ≤ (b-a)*(∫ u in Icc a b, g u^2) := by
    have hs := uIcc_subset_Icc ha hb
    have hk := S.large
    have hc : AbsolutelyContinuousOnInterval f a b :=
      hac.mono (by rw [uIcc_of_le (by linarith : -S.K ≤ S.K)]; exact hs)
    rw [uIcc_of_le hle] at hs
    have hm : volume.restrict (Icc a b) ≤ S.space := Measure.restrict_mono hs le_rfl
    have hg := ae_mono hm hd
    have he : (∫ u in Icc a b, g u) = f b-f a := by
      rw [← hc.integral_deriv_eq_sub,intervalIntegral.integral_of_le hle,
        ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae (EventuallyEq.symm hg)
    have hgm := (measurable_deriv f).aestronglyMeasurable.congr hg
    have hp := (integral_product_bound (integrable_const 1) (hi.mono_measure hm) hgm
      (ae_of_all _ fun u => ⟨zero_le_one,sq_nonneg _,by simp⟩)).2
    rw [he,integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,
      volume_real_Icc,max_eq_left (sub_nonneg.mpr hle),smul_eq_mul,mul_one] at hp
    rwa [sub_sq_comm] at hp
  rcases le_total x z with he|he
  · rw [uIcc_of_le he,abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact hh hx hz he
  rw [uIcc_of_ge he,abs_of_nonneg (sub_nonneg.mpr he),sub_sq_comm]
  exact hh hz hx he

def sq (v : ℝ × ℝ) := v.1^2+v.2^2

theorem sq_nonnegative (v : ℝ × ℝ) : 0 ≤ sq v := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem split (x z u v : ℝ × ℝ) :
    sq (x-z) ≤ 3*sq (x-u) + 3*sq (z-v) + 3*sq (u-v) := by
  have aux (a b c d : ℝ) :
      (a-b)^2 ≤ 3*(a-c)^2+3*(b-d)^2+3*(c-d)^2 := by
    nlinarith only [sq_nonneg ((a-c)+(b-d)),sq_nonneg ((a-c)-(c-d)),
      sq_nonneg ((b-d)+(c-d))]
  simp only [sq,Prod.fst_sub,Prod.snd_sub]
  linarith only [aux x.1 z.1 u.1 v.1,aux x.2 z.2 u.2 v.2]

end Strip

end
end LSV.Calibration.CIR
