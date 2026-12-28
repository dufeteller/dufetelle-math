/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Mean

/-! Stability of the factor pairing under a change of its factor profile. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [SFinite μ] {γ : Measure Y} [SFinite γ]

/-- The gap between two factor pairings is the factor pairing with the
difference profile. -/
theorem productL2FactorPairing_sub_profile {a b : Y → ℝ} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) :
    productL2FactorPairing μ ha-productL2FactorPairing μ hb = productL2FactorPairing μ (ha.sub hb) := by
  ext1 f
  let A := productL2FactorPairing μ ha
  let B := productL2FactorPairing μ hb
  let C := productL2FactorPairing μ (ha.sub hb)
  change A f-B f = C f
  apply Lp.ext
  have hf := Lp.memLp f
  filter_upwards [Lp.coeFn_sub (A f) (B f),productL2FactorPairing_ae μ ha f,
    productL2FactorPairing_ae μ hb f,productL2FactorPairing_ae μ (ha.sub hb) f,
    hf.aestronglyMeasurable.prodMk_left,hf.integrable_sq.prod_right_ae] with x hs hA hB hC hm hi
  have hm₂ := (memLp_two_iff_integrable_sq hm).mpr hi
  change A f x = _ at hA
  change B f x = _ at hB
  change C f x = _ at hC
  rw [hs,Pi.sub_apply,hA,hB,hC]
  have i₀ : Integrable (fun y => a y*f (x,y)) γ := ha.integrable_mul hm₂
  have i₁ : Integrable (fun y => b y*f (x,y)) γ := hb.integrable_mul hm₂
  calc
    _ = ∫ y, a y*f (x,y)-b y*f (x,y) ∂γ := (integral_sub i₀ i₁).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by
      change a y*f (x,y)-b y*f (x,y) = (a y-b y)*f (x,y)
      ring)

/-- The difference of the factor pairings has operator norm bounded by the
square-integrable difference of their profiles. -/
theorem norm_productL2FactorPairing_sub_profile_le {a b : Y → ℝ} (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) :
    ‖productL2FactorPairing μ ha-productL2FactorPairing μ hb‖ ≤ ‖(ha.sub hb).toLp (a-b)‖ := by
  rw [productL2FactorPairing_sub_profile]
  have h := norm_productL2FactorPairing_le μ (ha.sub hb)
  let C := (ha.sub hb).toLp (a-b)
  have he : (∫ y, (a-b) y^2 ∂γ) = ‖C‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ((ha.sub hb).coeFn_toLp).symm.mono fun y hy => by
      change (a-b) y = C y at hy
      change ((a-b) y)^2 = inner ℝ (C y) (C y)
      rw [hy,Real.inner_apply,pow_two]
  rwa [he,Real.sqrt_sq (norm_nonneg C)] at h

end DufetelleMath.MeasureTheory
