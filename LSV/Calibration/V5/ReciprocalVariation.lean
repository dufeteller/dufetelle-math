/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalMesh

/-!
# Increment estimates for the reciprocal on every confined path
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

theorem difference {b : ℝ → ℝ} (hi : IntegrableOn b (Ioc 0 T)) (hst : s ≤ t) :
    primitive b t - primitive b s = ∫ x in Ioc s.val t.val,b x := by
  have hh (u : Icc (0:ℝ) T) : IntervalIntegrable b volume 0 u.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u.2.1).mpr
      (hi.mono_set (Ioc_subset_Ioc le_rfl u.2.2))
  unfold primitive
  rw [← intervalIntegral.integral_of_le (show s.val ≤ t.val from hst),
      ← intervalIntegral.integral_of_le t.2.1,← intervalIntegral.integral_of_le s.2.1]
  exact intervalIntegral.integral_interval_sub_left (hh _) (hh _)

theorem variation (hst : s ≤ t) {b : ℝ → ℝ} (hi : IntegrableOn b (Ioc 0 T)) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), |inc hst (primitive b) n k| ≤
      primitive (fun x => |b x|) t - primitive (fun x => |b x|) s := by
  rw [← telescope hst _ n]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k)
  unfold inc
  rw [difference hi h,difference hi.abs h]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := volume.restrict (Ioc (uniformIntervalSubdivision s t hst n k).val
      (uniformIntervalSubdivision s t hst n (k+1)).val)) b

def slope (g y : ℝ) := -(g^2)/y^2
def curvature (g y : ℝ) := g^2/y^3

theorem cell (g x y m a : ℝ) (hx : 0 < x) (hy : 0 < y) (he : y-x = m+a) :
    reciprocal g y - reciprocal g x =
    slope g x*m + slope g x*a + curvature g x*m^2 +
    (g^2/(x^2*y)-curvature g x)*m^2 + g^2/(x^2*y)*(y-x+m)*a := by
  rw [show a = y-x-m by linarith]
  unfold reciprocal slope curvature
  field_simp
  ring

theorem square_bound (hst : s ≤ t) {M A : Icc (0:ℝ) T → ℝ} {f : ℕ → ℕ}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range (f n+1),
      ((inc hst M (f n) k)^2 - inc hst A (f n) k)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∑ k ∈ Finset.range (f n+1), |(inc hst M (f n) k)^2| ≤ A t-A s+1 := by
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  simp only [Finset.sum_sub_distrib,telescope] at hn
  simp only [abs_of_nonneg (sq_nonneg (_:ℝ))]
  linarith

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
