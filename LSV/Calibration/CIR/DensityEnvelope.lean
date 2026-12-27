/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityPair

/-!
# A single integrable Gaussian bound for all price ratios in each slab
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


def major (c C R L p θ : ℝ) (ν : ProbabilityMeasure ℝ) (y : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (L^((p-1)/θ) * (bell c C R x y)^(p-(p-1)/θ)) ∂(ν : Measure ℝ)

theorem major_mass (hc : 0 < c) (hC : 0 < C) (hL : 0 < L)
    (hp : 1 < p) (hθ' : 1-1/p < θ) (hR : 0 < R) (ν : ProbabilityMeasure ℝ) :
    (∫⁻ y : ℝ, major c C R L p θ ν y) =
      ENNReal.ofReal (L^((p-1)/θ)*V5.bellMass c C (p-(p-1)/θ)*R) := by
  let g (y x : ℝ) := ENNReal.ofReal (L^((p-1)/θ) * (bell c C R x y)^(p-(p-1)/θ))
  have hg : Measurable (Function.uncurry g) := by unfold g Function.uncurry bell; fun_prop
  unfold major
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  have he (x : ℝ) : (∫⁻ y : ℝ, g y x) =
      ENNReal.ofReal (L^((p-1)/θ)*V5.bellMass c C (p-(p-1)/θ)*R) := by
    have hu : 0 ≤ L^((p-1)/θ) := by positivity
    simp only [g,ENNReal.ofReal_mul hu]
    rw [lintegral_const_mul _ (by unfold bell; fun_prop),
      V5.bell_lintegral hc hC (V5.tail_exponent hp hθ') hR,mul_assoc,ENNReal.ofReal_mul hu]
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem mixture (A : Elliptic a T) (G : Transitions a T c C) (q : PriceDensity T Q)
    (hQ : PriceEquation a T Q) (hR : 0 < R) (hT : 2*R^2 ≤ T)
    (hz : z.1 ∈ band R) (hd : 0 < d) (hd' : d ≤ 1/4) (h : V5.Comparable a R d L θ)
    (hL : 0 < L) (hp : 1 < p) (hθ : 0 < θ) (hθ' : 1-1/p < θ)
    (hu : u ∈ slab z (d*R)) (hv : v ∈ slab z (d*R)) :
    ratio p (R*q.q u) (R*q.q v) ≤ major c C R L p θ (Q 0) z.2 := by
  have ht (w : Pt) (hw : w ∈ slab z (d*R)) : w.1 ∈ Ioc 0 T := by
    have he := V5.slab_time hd' hd hz hw
    exact ⟨(by positivity : 0 < 3/4*R^2).trans_le he.1,he.2.trans hT⟩
  have eq (w : Pt) (hw : w ∈ slab z (d*R)) :
      R*q.q w = ∫ x, R*start a x w ∂(Q 0 : Measure ℝ) := by
    rw [integral_const_mul,Regularization.mixture A q hQ (ht w hw) w.2]
  have pos := mul_pos hR (q.positive _ (ht v hv) v.2)
  rw [eq v hv] at pos
  rw [eq u hu,eq v hv]
  have hm (w : Pt) : Measurable (fun x => R*start a x w) :=
    measurable_const.mul ((V5.start_measurable A.measurable).comp
      (measurable_id.prodMk measurable_const))
  have hh (x : ℝ) : 0 < R*start a x v := by
    obtain ⟨_,_,hl⟩ := G.laws x
    exact mul_pos hR ((hl _ (ht v hv)).pos _)
  exact (V5.mixture_holder hp (hm v) hh
    ((Regularization.mixture_int G A.measurable (ht v hv) (Q 0) v.2).const_mul R)
    pos (hm u)).trans (lintegral_mono (single G hR hT hz hd hd' h hL hp hθ hθ' hu hv))

end DensityWindow

end
end LSV.Calibration.CIR
