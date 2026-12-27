/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceMixture
import LSV.Calibration.V5.MixtureScore

/-!
# Comparing prices at arbitrary pairs of points in a common slab
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band slab bell start Transitions scoreCost)
namespace DensityWindow

variable {a f : Field} {T p R d θ c C L B x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z u v : Pt}


def ratio (p b a : ℝ) := ENNReal.ofReal (|b|^p/a^(p-1))

theorem ratio_scale (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    ratio p (R*x) (R*y) = ENNReal.ofReal R * ratio p x y := by
  unfold ratio
  rw [abs_of_pos (mul_pos hR hx),abs_of_pos hx,Real.mul_rpow hR.le hx.le,
    Real.mul_rpow hR.le hy.le,Real.rpow_sub hR,Real.rpow_one,← ENNReal.ofReal_mul hR.le]
  congr 1
  field_simp

theorem single (G : Transitions a T c C) (hR : 0 < R) (hT : 2*R^2 ≤ T)
    (hz : z.1 ∈ band R) (hd : 0 < d) (hd' : d ≤ 1/4) (h : V5.Comparable a R d L θ)
    (hL : 0 < L) (hp : 1 < p) (hθ : 0 < θ) (hθ' : 1-1/p < θ)
    (hu : u ∈ slab z (d*R)) (hv : v ∈ slab z (d*R)) (x : ℝ) :
    ratio p (R*start a x u) (R*start a x v) ≤
      ENNReal.ofReal (L^((p-1)/θ) * (bell c C R x z.2)^(p-(p-1)/θ)) := by
  obtain ⟨M,hm,hb,hmax,hmin⟩ := G.local_height hR hT x hz hd hd' h
  obtain ⟨_,_,hl⟩ := G.laws x
  have hh (w : Pt) (hw : w ∈ slab z (d*R)) : 0 < R*start a x w := by
    have ht := V5.slab_time hd' hd hz hw
    exact mul_pos hR ((hl _ ⟨(by positivity : 0 < 3/4*R^2).trans_le ht.1,ht.2.trans hT⟩).pos _)
  apply ENNReal.ofReal_le_ofReal
  refine (V5.score_compensation hp hθ hm hL (hh v hv) (hmin v hv) _).trans ?_
  rw [abs_of_pos (hh u hu)]
  have he : R*start a x u ≤ M := by rw [mul_comm]; exact (le_div_iff₀ hR).mp (hmax _ hu)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (hh u hu).le he (zero_lt_one.trans hp).le)
    (by positivity : 0 ≤ (L/M)^((p-1)/θ))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow hm.le hb
    (V5.tail_exponent hp hθ').le) (by positivity : 0 ≤ L^((p-1)/θ)))
  rw [Real.div_rpow hL.le hm.le,Real.rpow_sub hm]
  exact le_of_eq (by ring)

end DensityWindow

end
end LSV.Calibration.CIR
