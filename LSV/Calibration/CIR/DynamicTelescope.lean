/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicGradient

/-!
# Convergence and telescoping of the singular term in §10.4
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)


def H (z : ℝ × ℝ) := U.layer n z * log (U.ratio n z)
def major (z : ℝ × ℝ) := C P.ν*(3+C P.ν+log (1/U.ℒ z))

theorem H_meas : Measurable (U.H n) :=
  (U.layer_meas _).mul (U.ratio_meas _).log

theorem H_zero : U.H 0 =ᵐ[U.law] fun _ => 0 := by
  filter_upwards [U.paid_values] with z hz
  rw [H,U.ratio_zero hz,log_one,mul_zero]

theorem H_limit (hz : U.Values z) :
    Tendsto (fun j => U.H j z) atTop (𝓝 (log (1/U.ℒ z))) := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have ht := (SmoothCut.L_limit Q).congr (fun j => he j)
  have hp := (U.ℒ_bounds hz.fibre).1
  simpa only [one_mul,H,ratio] using ht.mul ((ht.div_const (U.ℒ z)).log (one_div_pos.mpr hp).ne')

theorem H_bound (hz : U.Values z) : |U.H n z| ≤ U.major z := by
  have h₀ := U.layer_bounds n hz
  have h₁ := (U.ratio_bounds n hz).1
  have h₂ : U.ratio n z ≤ C P.ν/U.ℒ z :=
    div_le_div_of_nonneg_right h₀.1.2 (U.ℒ_bounds hz.fibre).1.le
  have hc := SmoothCut.pos P.ν
  have hl := U.ℒ_bounds hz.fibre
  have he : 0 ≤ log (1/U.ℒ z) := log_nonneg ((one_le_div hl.1).mpr hl.2)
  have hs : |log (U.ratio n z)| ≤ 3+C P.ν+log (1/U.ℒ z) := by
    refine abs_le.mpr ⟨?_,?_⟩
    · have h := log_le_log (by norm_num : (0:ℝ) < 1/3) h₁
      rw [one_div,log_inv] at h
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have hh := log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) h₁) h₂
    rw [log_div hc.ne' hl.1.ne'] at hh
    rw [one_div,log_inv]
    linarith [log_le_sub_one_of_pos hc]
  rw [H,abs_mul,abs_of_pos h₀.1.1]
  exact mul_le_mul h₀.1.2 hs (abs_nonneg _) hc.le

theorem major_L2 (hp : 1 ≤ p) (h : U.InverseMoment p K) : MemLp U.major 2 U.law := by
  have hh : MemLp (fun _ => 3+C P.ν) 2 U.law := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr ?_
    simpa only [mul_one] using U.one_budget.integrable.const_mul ((3+C P.ν)^2)
  have hl : MemLp (fun z => log (1/U.ℒ z)) 2 U.law := by
    simp only [one_div,log_inv]
    exact (U.log_inverse hp h).neg
  exact (hh.add hl).const_mul _

theorem H_pair (hp : 1 ≤ p) (h : U.InverseMoment p K) {g : Field} (hg : MemLp g 2 U.law) :
    (∀ n, Integrable (fun z => g z * U.H n z) U.law) ∧
    Tendsto (fun n => ∫ z, g z * U.H n z ∂U.law) atTop
      (𝓝 (∫ z, g z * log (1/U.ℒ z) ∂U.law)) := by
  have hi : Integrable (fun z => |g z| * U.major z) U.law :=
    hg.norm.integrable_mul (U.major_L2 hp h)
  have hm (j : ℕ) : AEStronglyMeasurable (fun z => g z * U.H j z) U.law :=
    hg.aestronglyMeasurable.mul (U.H_meas j).aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ z ∂U.law, ‖g z*U.H j z‖ ≤ |g z| * U.major z := by
    filter_upwards [U.paid_values] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (U.H_bound j hz) (abs_nonneg _)
  exact ⟨fun j => hi.mono' (hm j) (hb j),tendsto_integral_of_dominated_convergence _ hm hi hb
    (U.paid_values.mono fun z hz => (U.H_limit hz).const_mul (g z))⟩

def contribution := ∫ z, U.β z*(U.H (n+1) z-U.H n z) ∂U.law

theorem telescope (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, U.contribution j) atTop (𝓝 U.singular) := by
  obtain ⟨hi,ht⟩ := U.H_pair hp h (U.F.paid_score U.score)
  let a := fun k => ∫ z, U.β z*U.H k z ∂U.law
  have hz : a 0 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [U.H_zero] with z he
    simp only [he,mul_zero,Pi.zero_apply]
  have he (j : ℕ) : U.contribution j = a (j+1)-a j := by
    simp only [contribution,a,mul_sub,integral_sub (hi (j+1)) (hi j)]
  apply ht.congr
  intro k
  simp only [he,Finset.sum_range_sub a,hz,sub_zero]
  rfl

theorem H_square (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    Tendsto (fun n => ∫ z, (U.H n z - log (1/U.ℒ z))^2 ∂U.law) atTop (𝓝 0) := by
  have hh := U.major_L2 hp h
  have hi := ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh).const_mul 4
  rw [← MeasureTheory.integral_zero (ℝ × ℝ) ℝ (μ := U.law)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (((U.H_meas n).sub (measurable_const.div U.ℒ_meas).log).pow_const 2).aestronglyMeasurable)
    hi (fun n => ?_) ?_
  · filter_upwards [U.paid_values] with z hz
    have hl := le_of_tendsto ((U.H_limit hz).abs) (Eventually.of_forall fun j => U.H_bound j hz)
    have hn := U.H_bound n hz
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    have ht := (abs_sub _ _).trans (add_le_add hn hl)
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by ring)
  filter_upwards [U.paid_values] with z hz
  simpa only [sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using
    ((U.H_limit hz).sub_const (log (1/U.ℒ z))).pow 2

def active (c B : ℝ) := {z | B ≤ c*U.ratio n z}

theorem estimate_ten (hp : 0 ≤ p) (h : U.InverseMoment p K)
    {c B : ℝ} (hc : 0 < c) (hb : 0 < B) :
    Budget U.law ((U.active n c B).indicator (fun _ => 1))
      (((c*C P.ν)^p*K)*(U.N*B^(-p))) := by
  have ha := mul_pos hc (SmoothCut.pos P.ν)
  have hh : Budget U.law (fun z => (c*C P.ν)^p*U.ℒ z^(-p)) (((c*C P.ν)^p*K)*U.N) := by
    rw [mul_assoc]
    exact Dynamic.Budget.scale h (by positivity)
  refine hh.level (measurableSet_le measurable_const (measurable_const.mul (U.ratio_meas n))) hb ?_
  filter_upwards [U.paid_values] with z hz
  have hl := (U.ℒ_bounds hz.fibre).1
  refine ⟨by positivity,fun he => Dynamic.inverse_level ha hl hp hb ?_⟩
  have ht := mul_le_mul_of_nonneg_right (show B ≤ c*U.ratio n z from he) hl.le
  rw [ratio,mul_assoc,div_mul_cancel₀ _ hl.ne'] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (U.layer_bounds n hz).1.2 hc.le)

end Quadratic.Construction
end
end LSV.Calibration.CIR
