/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveSpatial
import LSV.Calibration.CIR.WavePrimitive

/-!
# The signed perturbation has zero mass and solves the weak price identity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


theorem mass_compact (t : ℝ) : HasCompactSupport (fun y => F.mass (t,y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (F.mass_inside t x h))

theorem velocity_compact (t : ℝ) : HasCompactSupport (fun y => F.velocity (t,y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (F.velocity_inside t x h))

theorem parts {u v : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (v x) x)
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) (hc : Continuous v)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    (∫ x, v x*k x) = -(∫ x, u x*deriv k x) := by
  have hh : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hd x) (fun x _ => (hk.differentiable (by simp) x).hasDerivAt)
    ((hh.mul (contDiff_infty_iff_deriv.mp hk).2.continuous).integrable_of_hasCompactSupport hu.mul_right)
    ((hc.mul hk.continuous).integrable_of_hasCompactSupport hv.mul_right)
    ((hh.mul hk.continuous).integrable_of_hasCompactSupport hu.mul_right)
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem mass_test (t : ℝ) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    (∫ x, F.mass (t,x)*k x) = ∫ x, F.seed (t,x)*(deriv (deriv k) x-deriv k x) := by
  have hx : Continuous (fun x => F.seedX (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (F.spatial t x).2.continuousAt
  have hm : Continuous (fun x => F.mass (t,x)) :=
    F.mass_cont.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (fun x => F.seed (t,x)) :=
    F.seed_cont.comp (continuous_const.prodMk continuous_id)
  have h₁ := parts (fun x => (F.spatial t x).1) (F.seed_compact t) (F.seedX_compact t) hx hk
  have hd := (contDiff_infty_iff_deriv.mp hk).2
  have h₂ := parts (fun x => (F.spatial t x).1) (F.seed_compact t) (F.seedX_compact t) hx hd
  have h₃ := parts (fun x => (F.spatial t x).2) (F.seedX_compact t)
    ((F.mass_compact t).sub (F.seedX_compact t)) (hm.sub hx) hk
  simp_rw [sub_mul] at h₃
  erw [integral_sub ((hm.mul hk.continuous).integrable_of_hasCompactSupport (F.mass_compact t).mul_right)
    ((hx.mul hk.continuous).integrable_of_hasCompactSupport (F.seedX_compact t).mul_right)] at h₃
  simp_rw [mul_sub]
  erw [integral_sub ((hs.mul (contDiff_infty_iff_deriv.mp hd).2.continuous).integrable_of_hasCompactSupport
    (F.seed_compact t).mul_right)
    ((hs.mul hd.continuous).integrable_of_hasCompactSupport (F.seed_compact t).mul_right)]
  simp only [Pi.mul_apply] at h₃ ⊢
  linarith

theorem mass_zero (t : ℝ) : (∫ x, F.mass (t,x)) = 0 := by
  simpa using F.mass_test t (k := fun _ => 1) contDiff_const

end Frequency

end Wave
end
end LSV.Calibration.CIR
