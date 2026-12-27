/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogPriceCost

/-!
# A continuous majorant for the canonical scalar flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {T m j s : ℝ}

open LSV.Interval (PriceDensity)
open ProbabilityTheory
variable {ν : ℝ → ProbabilityMeasure ℝ} (p : PriceDensity T ν) {G : ℝ × ℝ → ℝ}


def current (a : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  ((price a z+a z)*p.q z + a z*price p.q z)/2

variable {a₀ : ℝ × ℝ → ℝ}

structure Classical (a : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ p.q (slab (Ioo 0 T))
  coefficient : ContDiffOn ℝ ∞ a (slab (Ioo 0 T))
  equation : ∀ z ∈ slab (Ioo 0 T),
    HasDerivAt (row (current p a) z.1) (time p.q z) z.2

namespace Classical
variable {p} (A : Classical p a₀)
include A

theorem point (hz : z ∈ slab (Ioo 0 T)) : ContDiffAt ℝ ∞ p.q z :=
  A.smooth.contDiffAt ((isOpen_Ioo.preimage continuous_fst).mem_nhds hz)

theorem score_id (hz : z ∈ slab (Ioo 0 T)) : p.score z = price p.q z/p.q z :=
  congrArg (· / p.q z) (p.slope_eq (hx (A.point hz)))

theorem flow (N : ℕ) (hc : 1 ≤ C)
    (hb : ∀ z ∈ slab (Ioo 0 T), |a₀ z| ≤ C ∧ |price a₀ z| ≤ C) :
    Flow (Ioo 0 T) N p.q (current p a₀) (majorant p N C) := by
  have hp (z) (hz : z ∈ slab (Ioo 0 T)) : 0 < p.q z := p.positive _ (Ioo_subset_Ioc_self hz) _
  have ho : IsOpen (slab (Ioo 0 T)) := isOpen_Ioo.preimage continuous_fst
  have hq := A.smooth.continuousOn
  have ha := A.coefficient.continuousOn
  have hq' : ContinuousOn (price p.q) (slab (Ioo 0 T)) :=
    (A.smooth.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have ha' : ContinuousOn (price a₀) (slab (Ioo 0 T)) :=
    (A.coefficient.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hs : ContinuousOn p.score (slab (Ioo 0 T)) :=
    (hq'.div hq fun z hz => (hp z hz).ne').congr (fun _ hz => A.score_id hz)
  have he : 1 ≤ C^N*2^N := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hc) (one_le_pow₀ (by norm_num))
  have hd (z) (hz : z ∈ slab (Ioo 0 T)) : p.q z + charge p N z ≤ majorant p N C z :=
    le_mul_of_one_le_left (add_nonneg (hp z hz).le
      (mul_nonneg (hp z hz).le (pow_nonneg (abs_nonneg _) _))) he
  refine ⟨⟨isOpen_Ioo,p.measurable,measurable_const.mul (p.measurable.add (charge_meas p _)),
    hq,continuousOn_const.mul (hq.add (hq.mul (hs.abs.pow _))),hp,
    fun z hz => (le_add_of_nonneg_right (mul_nonneg (hp z hz).le
      (pow_nonneg (abs_nonneg _) _))).trans (hd z hz)⟩,
    A.smooth,(((ha'.add ha).mul hq).add (ha.mul hq')).div_const _,A.equation,?_,?_⟩
  · intro z hz
    have hu := hd z hz
    unfold charge at hu
    rw [A.score_id hz,abs_div,abs_of_pos (hp z hz)] at hu
    exact (le_add_of_nonneg_left (hp z hz).le).trans hu
  intro z hz
  obtain ⟨h1,h2⟩ := hb z hz
  have hr := hp z hz
  have hc' := zero_le_one.trans hc
  have hh : |current p a₀ z|/p.q z ≤ C*(1+|p.score z|) := by
    rw [← abs_of_pos hr,← abs_div,show current p a₀ z / p.q z =
      ((price a₀ z+a₀ z)+a₀ z*p.score z)/2 by
        rw [current,A.score_id hz]; field_simp]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [abs_add_le (price a₀ z) (a₀ z),mul_le_mul_of_nonneg_right h1
      (abs_nonneg (p.score z)),mul_nonneg hc' (abs_nonneg (p.score z))]
  have hh' : (1+|p.score z|)^N ≤ 2^N*(1+|p.score z|^N) := by
    simpa only [Real.rpow_natCast] using one_add_rpow_le _ N (abs_nonneg (p.score z)) (by positivity)
  have ht := pow_le_pow_left₀ (by positivity) hh N
  rw [mul_pow] at ht
  exact (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left hh' (pow_nonneg hc' _))) hr.le).trans_eq
      (by unfold majorant charge; ring)

end Classical

end LogApprox
end
end LSV.Calibration.CIR
