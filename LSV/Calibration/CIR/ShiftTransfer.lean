/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityComparison
import LSV.Calibration.CIR.RelativeBands

/-!
# Transferring a relative moment across a small displacement of the price
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band scoreCost measurable_scoreCost)
open Flux (radius radius_pos radius_le)
namespace Morrey

variable {T p R d s B M L τ e x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z : Pt} {a f g J : Field} {n : ℕ}


def translateX (x : ℝ) (f : Field) : Field := fun z => f (z.1,z.2+x)

theorem translate_meas (hf : Measurable f) (x : ℝ) : Measurable (translateX x f) :=
  hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))

theorem transfer_scalar (hτ : 0 < τ) (hx : 0 < x) (hy : 0 < y) (b : ℝ) :
    DensityWindow.ratio p b x ≤
      ENNReal.ofReal (τ^(p/2)) * DensityWindow.ratio (2*p) b y +
      ENNReal.ofReal (τ^(-(p/2))) * DensityWindow.ratio (2*p-1) y x := by
  let A := τ^(p/2) * (|b|^(2*p)/y^(2*p-1))
  let C := τ^(-(p/2)) * (|y|^(2*p-1)/x^(2*p-1-1))
  have ha : 0 ≤ A := by unfold A; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have he : (|b|^p/x^(p-1))^2 = A*C := by
    unfold A C
    rw [abs_of_pos hy,Real.rpow_neg hτ.le,show 2*p-1-1 = (p-1)*↑(2:ℕ) by push_cast; ring,
      mul_comm (2:ℝ) p,← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_mul_natCast (abs_nonneg _),Real.rpow_mul_natCast hx.le]
    field_simp
  unfold DensityWindow.ratio
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add ha hc]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg ha hc,sq_nonneg A,sq_nonneg C]

theorem transfer_price (q : PriceDensity T Q) (hτ : 0 < τ)
    (ht : t ∈ Ioc 0 T) (hf : Measurable f)
    (h : (∫⁻ y : ℝ, DensityWindow.ratio (2*p-1) (q.q (t,y+x)) (q.q (t,y))) ≤
      ENNReal.ofReal B) :
    payment q.q (translateX x f) p t ≤
      ENNReal.ofReal (τ^(p/2))*payment q.q f (2*p) t + ENNReal.ofReal (τ^(-(p/2)))*ENNReal.ofReal B := by
  have hm : Measurable (fun y : ℝ => scoreCost (2*p) q.q f (t,y+x)) :=
    (measurable_scoreCost q.measurable hf).comp (measurable_const.prodMk (measurable_id.add_const x))
  unfold payment
  rw [← lintegral_add_right_eq_self (fun y => scoreCost (2*p) q.q f (t,y)) x]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right h _))
  erw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (measurable_const.mul hm)]
  exact lintegral_mono fun y =>
    transfer_scalar hτ (q.positive t ht y) (q.positive t ht (y+x)) (f (t,y+x))

end Morrey

end
end LSV.Calibration.CIR
