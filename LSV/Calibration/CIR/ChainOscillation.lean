/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainRatio
import LSV.Calibration.CIR.FluxScale

/-!
# Testing a smoothed ratio against a Lipschitz multiplier
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open scoped ContDiff
open V5 (bump_compact bump_support)
variable {k : ℝ → ℝ}


theorem average_bound (hd : 0 < δ) (hf : ∀ y, |x-y| ≤ δ → |f y| ≤ L) :
    |spread (scalarScaledBump δ) f x| ≤ L := by
  let k := scalarScaledBump δ
  have hi := ((scalarScaledBump_integrable δ hd).comp_sub_left x).mul_const L
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarScaledBump_nonnegative δ hd _),
      Real.norm_eq_abs]
    by_cases hw : |x-y| ≤ δ
    · exact mul_le_mul_of_nonneg_left (hf y hw) (scalarScaledBump_nonnegative δ hd _)
    simp [scalarScaledBump_zero δ hd _ (le_of_not_ge hw)]
  rw [integral_mul_const,integral_sub_left_eq_self,scalarScaledBump_mass δ hd,one_mul]

theorem center (hk : Continuous k) (hc : HasCompactSupport k) (hf : Integrable f) (x a : ℝ) :
    spread k (fun y => f y-a) x = spread k f x - (∫ y, k y)*a := by
  unfold spread
  simp_rw [mul_sub]
  rw [integral_sub (product hk hc hf x).2
    (((hk.integrable_of_hasCompactSupport hc).comp_sub_left x).mul_const _),
    integral_mul_const,integral_sub_left_eq_self]

theorem derivative_bound (hd : 0 < δ) (hf : Integrable f)
    (hu : ∀ y, |x-y| ≤ δ → |f y-a| ≤ L)
    (hk : ∀ z, |deriv (scalarScaledBump δ) z| ≤ K/δ^2) :
    |spread (deriv (scalarScaledBump δ)) f x| ≤ 2*K/δ*L := by
  have he := center (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth δ)).2.continuous
    (bump_compact hd).deriv hf x a
  rw [dx_mass hd,zero_mul,sub_zero] at he
  rw [← he,spread,← Real.norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (x-δ) (x+δ)) (fun y hy => by
      have hh : δ < |x-y| := by
        by_contra! h
        obtain ⟨_,_⟩ := abs_le.mp h
        exact hy ⟨by linarith, by linarith⟩
      rw [dx_zero hd hh,zero_mul])]
  refine (norm_setIntegral_le_of_norm_le_const (C := K/δ^2*L) (by simp) ?_).trans_eq ?_
  · intro y hy
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hk _) (hu y (abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩))
      (abs_nonneg _) ((abs_nonneg _).trans (hk (x-y)))
  rw [volume_real_Icc,show x+δ-(x-δ)=2*δ by ring,max_eq_left (by positivity)]
  field_simp

structure Mult (a b K L : ℝ) (A : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < L
  meas : Measurable (Function.uncurry A)
  bound : ∀ y, ∀ z ∈ Icc a b, |A y z| ≤ L
  zero : ∀ y, K < |y| → ∀ z ∈ Icc a b, A y z = 0
  lip : ∀ x y, ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |A y z - A x w| ≤ L*(|x-y|+|z-w|)

def weight (A : ℝ → ℝ → ℝ) (δ : ℝ) (f g : ℝ → ℝ) (y : ℝ) := A y (avg δ f g y)
def approx (A : ℝ → ℝ → ℝ) (δ : ℝ) (f g : ℝ → ℝ) :=
  spread (scalarScaledBump δ) (weight A δ f g)
def slope (A : ℝ → ℝ → ℝ) (δ : ℝ) (f g : ℝ → ℝ) :=
  spread (deriv (scalarScaledBump δ)) (weight A δ f g)

namespace Ratio
variable {A : ℝ → ℝ → ℝ} (H : Ratio a b f g h) (V : Mult a b K L A)
include H V

theorem integrable (hd : 0 < δ) : Integrable (weight A δ f g) := by
  have hm : Measurable (weight A δ f g) := V.meas.comp (measurable_id.prodMk (H.meas δ))
  have hi : IntegrableOn (weight A δ f g) (Icc (-K) K) :=
    Integrable.of_bound hm.aestronglyMeasurable L (ae_of_all _ fun y =>
      V.bound y _ (H.inside hd y))
  apply (hi.integrable_indicator measurableSet_Icc).congr
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ Icc (-K) K
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    exact (V.zero _ (lt_of_not_ge (mt abs_le.mp hy)) _ (H.inside hd y)).symm

theorem osc (hd : 0 < δ) (hy : |x-y| ≤ δ)
    (hu : ∀ z, |z-x| ≤ 2*δ → |h z-h x| ≤ M) :
    |weight A δ f g y-A x (h x)| ≤ L*(δ+M) :=
  (V.lip _ _ _ (H.inside hd y) _ (H.range x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hy (H.close hd hy hu)) V.pos.le)

theorem approx_limit (x : ℝ) :
    Tendsto (fun n => approx A (Flux.radius n) f g x) atTop (𝓝 (A x (h x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hL := V.pos
  let e := ε/(4*L)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (H.hc.continuousAt (x := x)) e he
  filter_upwards [Flux.radius_limit.eventually (gt_mem_nhds he),
    Flux.radius_limit.eventually (gt_mem_nhds (half_pos hr))] with n hn hm
  have hd := Flux.radius_pos n
  have hw := center (scalarScaledBump_smooth _).continuous (bump_compact hd)
    (H.integrable V hd) x (A x (h x))
  rw [scalarScaledBump_mass _ hd,one_mul] at hw
  rw [Real.dist_eq,approx,← hw]
  refine lt_of_le_of_lt (average_bound (L := L*(Flux.radius n+e)) hd fun y hy =>
    H.osc V hd hy fun z hz => ?_) ?_
  · simpa only [Real.dist_eq] using (hc (x := z) (by rw [Real.dist_eq]; linarith)).le
  have : L*e = ε/4 := by unfold e; field_simp
  nlinarith [mul_lt_mul_of_pos_left hn hL]

end Ratio

end Chain

end
end LSV.Calibration.CIR
