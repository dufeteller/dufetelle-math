/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Two power weights for a multiplier vanishing at zero

The estimates use the lower primitive below the split and the upper
primitive above it. See docs/POWER_TAIL.md for the analytical application.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Calibration.Comparison.PowerTail

/-- The lower primitive incurs a loss of at most 1/p, up to the
explicit inner endpoint. W has logarithmic slope -2p. -/
theorem lower_gain {a b p : ℝ} (hab : a ≤ b) (ha : 0 < a) (hp : 0 < p)
    {W P U : ℝ → ℝ} (hw : AbsolutelyContinuousOnInterval W a b)
    (hf : AbsolutelyContinuousOnInterval P a b)
    (hn : ∀ y ∈ Icc a b, 0 ≤ W y)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc a b),
      HasDerivAt W (-2*p*W y/y) y ∧ HasDerivAt P (U y) y)
    (hi : IntegrableOn (fun y => W y*U y*P y) (Ioc a b))
    (he : IntegrableOn (fun y => W y*y*U y^2) (Ioc a b)) :
    p*(∫ y in Ioc a b, W y*U y*P y) ≤
      (∫ y in Ioc a b, W y*y*U y^2) + p*W a*P a^2/2 := by
  have hc := (hw.mul hf).mul hf
  have hh := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at hh
  have hle := integral_mono_ae
    ((hi.const_mul p).add (hc.intervalIntegrable_deriv.1.const_mul (p/2))) he (by
      filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with y hy h
      have hy' := ha.trans h.1
      simp only [Pi.add_apply, ((hy.1.mul hy.2).mul hy.2).deriv, Pi.mul_apply]
      have hq := mul_nonneg (hn y (Ioc_subset_Icc_self h))
        (sq_nonneg (y*U y-p*P y))
      field_simp
      linarith only [hq])
  simp only [Pi.add_apply] at hle
  rw [integral_add (hi.const_mul _) (hc.intervalIntegrable_deriv.1.const_mul _),
    integral_const_mul, integral_const_mul, hh] at hle
  simp only [Pi.mul_apply] at hle
  linarith [mul_nonneg (mul_nonneg hp.le (hn b ⟨hab,le_rfl⟩)) (sq_nonneg (P b))]

/-- The upper primitive is favorable for any increasing weight. -/
theorem upper_gain {a b : ℝ} (hab : a ≤ b)
    {W S U G : ℝ → ℝ} (hw : AbsolutelyContinuousOnInterval W a b)
    (hf : AbsolutelyContinuousOnInterval S a b)
    (hn : 0 ≤ W a)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc a b),
      HasDerivAt W (G y) y ∧ 0 ≤ G y ∧ HasDerivAt S (-U y) y)
    (hi : IntegrableOn (fun y => W y*U y*S y) (Ioc a b)) :
    -(W b*S b^2) ≤ 2*(∫ y in Ioc a b, W y*U y*S y) := by
  have hc := (hw.mul hf).mul hf
  have hh := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at hh
  have hle := integral_mono_ae (hi.const_mul (-2 : ℝ)) hc.intervalIntegrable_deriv.1 (by
    filter_upwards [hd] with y hy
    rw [((hy.1.mul hy.2.2).mul hy.2.2).deriv]
    simp only [Pi.mul_apply]
    linarith [mul_nonneg hy.2.1 (sq_nonneg (S y))])
  rw [hh,integral_const_mul] at hle
  simp only [Pi.mul_apply] at hle
  linarith [mul_nonneg hn (sq_nonneg (S a))]

/-- E is the total diagonal energy, F its lower part. D and C are
the mass of the tail difference and its pairing with the tilt error. -/
theorem reserve {p E F L G D C r : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hs : r < 1-1/p)
    (he : 0 ≤ E) (hf : F ≤ E) (hl : p*L ≤ F) (hg : 0 ≤ G)
    (hd : p*D^2 ≤ E) (hc : C^2 ≤ p*r^2*E) :
    0 < 1-1/p-r ∧ (1-1/p-r)*E ≤ E-L+G+C*D := by
  have hn : 0 < p := by linarith
  have hq : (C*D)^2 ≤ (r*E)^2 := by
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg D)
    have h' := mul_le_mul_of_nonneg_left hd (show 0 ≤ r^2*E by positivity)
    linarith
  have hu : -(r*E) ≤ C*D := by nlinarith [mul_nonneg hr he]
  refine ⟨sub_pos.mpr hs, ?_⟩
  have hh : L ≤ 1/p*E := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn, mul_comm]
    exact hl.trans hf
  linarith

/-- At the lower boundary conjugation by the power y^p changes the
diffusion and drift terms together. The mixed products cancel. -/
theorem conjugated_density (p y h g d b : ℝ) (hy : 0 < y) :
    -d*(g+p/y*h)*(g-p/y*h) - 2*b*(g+p/y*h)*h =
      -d*g^2 - 2*b*g*h + p*(p*d-2*b*y)/y^2*h^2 := by
  field_simp
  ring

theorem boundary_sign {p ν y h σ : ℝ} (hp : 1 < p) (hv : p < ν)
    (hy : 0 < y) (hs : 0 ≤ σ) :
    p*(p*(σ*y)-2*(ν*σ/2)*y)/y^2*h^2 ≤ 0 := by
  have hq : p*(σ*y)-2*(ν*σ/2)*y ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right hv.le (mul_nonneg hs hy.le)]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hq) (sq_nonneg _)) (sq_nonneg _)

end LSV.Calibration.Comparison.PowerTail
