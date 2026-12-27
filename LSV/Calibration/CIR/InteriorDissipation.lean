/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCoercive

/-!
# An integrated occupation estimate with zero initial trace
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)


abbrev slab (T R : ℝ) := (times T).prod (region R)

theorem cancellation (hT : 0 < T) (h₀ : u 0 = 0)
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hr : ∀ᵐ t ∂times T, v t = 2*deriv u t) :
    0 ≤ ∫ t, u t*v t ∂times T := by
  have he := hu.integral_deriv_mul_eq_sub hu
  rw [h₀,zero_mul,sub_zero,intervalIntegral.integral_of_le hT.le] at he
  refine le_trans (mul_self_nonneg (u T)) (le_of_eq ?_)
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [hr] with t ht
  rw [ht]
  ring

def budget (T R c K : ℝ) := (∫ _ : ℝ, priceCost R c K ∂times T)/c

variable {U W P : Point → ℝ}

theorem integrate (hc : 0 < c) (hu : Integrable (fun z => U z*W z) (slab T R))
    (hp : Integrable P (slab T R))
    (ht : ∀ z, 0 ≤ ∫ t, U (t,z)*W (t,z) ∂times T)
    (hx : ∀ᵐ t ∂times T, (∫ z, U (t,z)*W (t,z) ∂region R) +
        c*(∫ z, P (t,z) ∂region R) ≤ priceCost R c K) :
    (∫ z, P z ∂slab T R) ≤ budget T R c K := by
  have hz : 0 ≤ ∫ t, ∫ z, U (t,z)*W (t,z) ∂region R ∂times T := by
    rw [← integral_prod _ hu,integral_prod_symm _ hu]
    exact integral_nonneg ht
  rw [budget,le_div_iff₀' hc,integral_prod _ hp,← integral_const_mul]
  have hv := hp.integral_prod_left.const_mul c
  refine le_trans (le_add_of_nonneg_left hz) ?_
  rw [← integral_add hu.integral_prod_left hv]
  exact integral_mono_ae (hu.integral_prod_left.add hv) (integrable_const _) hx

theorem dissipation (hc : 0 < c) (hT : 0 < T) (h₀ : ∀ z, U (0,z) = 0)
    (hu : Integrable (fun z => U z*W z) (slab T R)) (hp : Integrable P (slab T R))
    (hac : ∀ z, AbsolutelyContinuousOnInterval (fun t => U (t,z)) 0 T)
    (hr : ∀ z, ∀ᵐ t ∂times T, W (t,z) = 2*deriv (fun s => U (s,z)) t)
    (hx : ∀ᵐ t ∂times T, (∫ z, U (t,z)*W (t,z) ∂region R) +
        c*(∫ z, P (t,z) ∂region R) ≤ priceCost R c K) :
    (∫ z, P z ∂slab T R) ≤ budget T R c K :=
  integrate hc hu hp (fun z => cancellation hT (h₀ z) (hac z) (hr z)) hx

end InteriorDensity


end
end LSV.Calibration.CIR
