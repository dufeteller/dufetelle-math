/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tail coercivity in log variance

In the monotone coordinate t = log(V/Vmin), the two sides of a
step reference tail reduce to primitives with one pinned endpoint.
The scalar inequality below uses a Riccati square completion.
-/

open MeasureTheory Set Real
namespace LSV.Calibration.Comparison
set_option autoImplicit false
noncomputable section

private def slopeBarrier (T k x : ℝ) := k * tan (k * (T-x))

private theorem barrier_spec {T k : ℝ} (ht : 0 ≤ T) (hk : 0 < k)
    (hlt : k*T < π/2) :
    AbsolutelyContinuousOnInterval (slopeBarrier T k) 0 T ∧
    slopeBarrier T k T = 0 ∧
    ∀ x ∈ Icc 0 T, HasDerivAt (slopeBarrier T k)
      (-(k^2 + slopeBarrier T k x ^ 2)) x := by
  have hc (x) (hx : x ∈ Icc 0 T) : cos (k*(T-x)) ≠ 0 := by
    apply (cos_pos_of_mem_Ioo _).ne'
    constructor
    · linarith [mul_nonneg hk.le (sub_nonneg.mpr hx.2), Real.pi_pos]
    · nlinarith [hx.1]
  have hm : ContDiffOn ℝ 1 (slopeBarrier T k) (Icc 0 T) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hu : ContDiffAt ℝ 1 tan (k*(T-x)) := Real.contDiffAt_tan.mpr (hc x hx)
    have hs : ContDiffAt ℝ 1 (fun t => k*(T-t)) x := by fun_prop
    have hc' := hu.comp (f := fun t => k*(T-t)) x hs
    exact (contDiffAt_const (c := k)).mul hc'
  obtain ⟨K,hK⟩ := hm.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  rw [← uIcc_of_le ht] at hK
  refine ⟨hK.absolutelyContinuousOnInterval,by simp [slopeBarrier],?_⟩
  intro x hx
  have h := ((Real.hasDerivAt_tan (hc x hx)).comp x
    (((hasDerivAt_id' x).const_sub T).const_mul k)).const_mul k
  change HasDerivAt (slopeBarrier T k) _ x at h
  convert h using 1
  unfold slopeBarrier
  rw [tan_eq_sin_div_cos]
  have := hc x hx
  field_simp
  linarith [Real.sin_sq_add_cos_sq (k*(T-x))]

/-- A one-sided Wirtinger estimate. The endpoint at zero is fixed and
there is no boundary assumption at T. -/
theorem pinned_wirtinger {T k : ℝ} (ht : 0 ≤ T) (hk : 0 < k) (hlt : k*T < π/2)
    {f u : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval f 0 T) (hz : f 0 = 0)
    (hd : ∀ᵐ x ∂volume.restrict (Ioc 0 T), HasDerivAt f (u x) x)
    (hi : IntegrableOn (fun x => u x ^ 2) (Ioc 0 T)) :
    k^2 * (∫ x in Ioc 0 T, f x ^ 2) ≤ ∫ x in Ioc 0 T, u x ^ 2 := by
  obtain ⟨hb,he,hb'⟩ := barrier_spec ht hk hlt
  have hc := (hb.mul ha).mul ha
  have hh := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hh
  simp only [Pi.mul_apply, he, hz, zero_mul, mul_zero, sub_zero] at hh
  have hf : IntegrableOn (fun x => f x ^ 2) (Ioc 0 T) := by
    have h := ha.continuousOn
    rw [uIcc_of_le ht] at h
    exact (h.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle := integral_mono_ae hc.intervalIntegrable_deriv.1
    (hi.sub (hf.const_mul (k^2))) (by
      filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with x hx hx'
      rw [(((hb' x (Ioc_subset_Icc_self hx')).mul hx).mul hx).deriv]
      simp only [Pi.mul_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (u x - slopeBarrier T k x * f x)])
  simp only [Pi.sub_apply] at hle
  rw [hh,integral_sub hi (hf.const_mul (k^2)),integral_const_mul] at hle
  linarith

/-- The two log-variance orientations have conjugated input u + v
and flux u - v with |v| = |f|/2. This controls the pairing uniformly
for every subinterval of a fixed length strictly less than π. -/
theorem log_variance_coercivity {T k : ℝ} (ht : 0 ≤ T) (hk : 1/2 < k)
    (hlt : k*T < π/2) {f u v : ℝ → ℝ}
    (ha : AbsolutelyContinuousOnInterval f 0 T) (hz : f 0 = 0)
    (hd : ∀ᵐ x ∂volume.restrict (Ioc 0 T), HasDerivAt f (u x) x)
    (hi : IntegrableOn (fun x => u x ^ 2) (Ioc 0 T))
    (hv : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 4 * (v x)^2 = (f x)^2)
    (hi' : IntegrableOn (fun x => (u x + v x)^2) (Ioc 0 T)) :
    0 < (2*k-1)/(2*k+1) ∧
    (2*k-1)/(2*k+1) * (∫ x in Ioc 0 T, (u x + v x)^2) ≤
      ∫ x in Ioc 0 T, (u x + v x)*(u x - v x) := by
  have hp : 0 < k := by linarith
  have h₁ : 0 < 2*k-1 := by linarith
  have h₂ : 0 < 2*k+1 := by linarith
  refine ⟨div_pos h₁ h₂,?_⟩
  have hw := pinned_wirtinger ht hp hlt ha hz hd hi
  have hf : IntegrableOn (fun x => f x ^ 2) (Ioc 0 T) := by
    have h := ha.continuousOn
    rw [uIcc_of_le ht] at h
    exact (h.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (fun x => (u x + v x)*(u x - v x)) =ᵐ[volume.restrict (Ioc 0 T)]
      fun x => u x ^ 2 - (1/4:ℝ) * f x ^ 2 := by
    filter_upwards [hv] with x hx
    nlinarith
  rw [integral_congr_ae he, integral_sub hi (hf.const_mul _),integral_const_mul,
    div_mul_eq_mul_div, div_le_iff₀ h₂]
  have hle := integral_mono_ae (hi'.const_mul (2*k))
    ((hi.const_mul (2*k+1)).add (hf.const_mul (k^2+k/2))) (by
      filter_upwards [hv] with x hx
      simp only [Pi.add_apply]
      rw [← hx]
      nlinarith [sq_nonneg (u x - 2*k*v x)])
  simp only [Pi.add_apply] at hle
  rw [integral_add (hi.const_mul (2*k+1)) (hf.const_mul (k^2+k/2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at hle
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
  linarith only [mul_le_mul_of_nonneg_left hle h₁.le,
    mul_le_mul_of_nonneg_left hw h₂.le]

open scoped Interval

def leftTest (t : ℝ) := exp (t/2) * (sin (t/2) + cos (t/2))
def rightTest (t : ℝ) := exp (t/2) * (sin (t/2) - cos (t/2))

/-- The two endpoint reference tails act on the two critical tests
by a signed exchange. The integration variable is log variance. -/
theorem critical_exchange (t : ℝ) :
    leftTest t - (∫ x in (0:ℝ)..t, leftTest x) = -rightTest t ∧
    rightTest t + (∫ x in t..π, rightTest x) = leftTest t := by
  let f := fun x : ℝ => 2 * exp (x/2) * sin (x/2)
  let g := fun x : ℝ => -(2 * exp (x/2) * cos (x/2))
  have h (x : ℝ) := (hasDerivAt_id' x).div_const (2:ℝ)
  have hf (x : ℝ) : HasDerivAt f (leftTest x) x := by
    convert (((h x).exp.const_mul 2).mul (h x).sin) using 1
    unfold leftTest
    ring
  have hg (x : ℝ) : HasDerivAt g (rightTest x) x := by
    convert (((h x).exp.const_mul 2).mul (h x).cos).neg using 1
    unfold rightTest
    ring
  have hc : Continuous leftTest := by unfold leftTest; fun_prop
  have hd : Continuous rightTest := by unfold rightTest; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
        (hc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
        (hd.intervalIntegrable _ _)]
  simp only [f,g,zero_div,Real.sin_zero,Real.cos_pi_div_two,mul_zero,neg_zero,
    sub_zero,zero_sub,leftTest,rightTest]
  constructor <;> ring

/-- No positive common diagonal coercivity for these two endpoint tests.
The test measure can include any positive weight on a nontrivial interval. -/
theorem critical_obstruction (μ : Measure ℝ) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < (∫ x, leftTest x ^ 2 ∂μ) + ∫ x, rightTest x ^ 2 ∂μ) :
    ¬ ((c * (∫ x, leftTest x ^ 2 ∂μ) ≤
          ∫ x, leftTest x * (leftTest x - ∫ z in (0:ℝ)..x, leftTest z) ∂μ) ∧
      (c * (∫ x, rightTest x ^ 2 ∂μ) ≤
          ∫ x, rightTest x * (rightTest x + ∫ z in x..π, rightTest z) ∂μ)) := by
  rintro ⟨hl,hr⟩
  have e₁ (x : ℝ) := (critical_exchange x).1
  have e₂ (x : ℝ) := (critical_exchange x).2
  simp_rw [e₁, mul_neg, integral_neg] at hl
  simp_rw [e₂, mul_comm (rightTest _) (leftTest _)] at hr
  linarith [mul_pos hc hpos]

/-- The actual Volterra operators in the two orientations use s = -1
and s = 1. The input may be discontinuous. -/
theorem oriented_volterra {T k s : ℝ} (ht : 0 ≤ T) (hk : 1/2 < k)
    (hlt : k*T < π/2) (hs : s^2 = 1) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume 0 T)
    (he : IntegrableOn (fun x => exp (s*x) * f x ^ 2) (Ioc 0 T)) :
    (2*k-1)/(2*k+1) * (∫ x in Ioc 0 T, exp (s*x) * f x ^ 2) ≤
      ∫ x in Ioc 0 T, exp (s*x) * f x * (f x + s*(∫ z in (0:ℝ)..x, f z)) := by
  let a := fun x => exp (s*x/2)
  let F := fun x => ∫ z in (0:ℝ)..x, f z
  let g := fun x => a x * F x
  let u := fun x => a x * f x + (s/2) * g x
  let v := fun x => -(s/2) * g x
  have hc : ContDiffOn ℝ 1 a (uIcc 0 T) := by unfold a; fun_prop
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have h0 : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have ha : AbsolutelyContinuousOnInterval g 0 T :=
    hK.absolutelyContinuousOnInterval.mul (hi.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hz : g 0 = 0 := by simp [g,F]
  have hd : ∀ᵐ x ∂volume.restrict (Ioc 0 T), HasDerivAt g (u x) x := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with x hx h'
    have hF : HasDerivAt F (f x) x :=
      hx (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self h') 0 h0
    have hu : HasDerivAt a (a x * (s/2)) x := by
      simpa only [a,mul_one] using (((hasDerivAt_id' x).const_mul s).div_const 2).exp
    convert hu.mul hF using 1
    unfold u g
    ring
  have heq (x : ℝ) : a x ^ 2 = exp (s*x) := by
    rw [show a x = exp (s*x/2) from rfl, pow_two, ← Real.exp_add, add_halves]
  have hu : IntegrableOn (fun x => u x ^ 2) (Ioc 0 T) := by
    have hf : MemLp (fun x => a x * f x) 2 (volume.restrict (Ioc 0 T)) := by
      refine (memLp_two_iff_integrable_sq
        ((show Continuous a by unfold a; fun_prop).aestronglyMeasurable.mul
          hi.1.aestronglyMeasurable)).mpr ?_
      simpa only [Pi.mul_apply,mul_pow,heq,IntegrableOn] using he
    have hg : MemLp g 2 (volume.restrict (Ioc 0 T)) :=
      by
        have h := ha.continuousOn
        rw [uIcc_of_le ht] at h
        exact (memLp_two_iff_integrable_sq
          ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
          ((h.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    exact (hf.add (hg.const_mul (s/2))).integrable_sq
  have hv : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 4 * (v x)^2 = g x ^ 2 :=
    ae_of_all _ fun x => by unfold v; rw [mul_pow,neg_sq,div_pow,hs]; ring
  have h₁ (x) : (u x + v x)^2 = exp (s*x) * f x^2 := by
    rw [← heq,← mul_pow]
    unfold u v
    ring
  have h₂ (x) : (u x + v x)*(u x - v x) = exp (s*x)*f x*(f x + s*F x) := by
    rw [← heq]
    unfold u v g
    ring
  have hh := (log_variance_coercivity ht hk hlt ha hz hd hu hv
    (by simp_rw [h₁]; exact he)).2
  simp_rw [h₁,h₂] at hh
  exact hh

end
end LSV.Calibration.Comparison
