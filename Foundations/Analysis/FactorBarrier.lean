/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Compact smooth logarithmic barriers at the zero boundary of a square-root diffusion. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

noncomputable section

private def factorBump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

private def factorProfile (x : ℝ) := factorBump x * (-Real.log x)

private theorem factorProfile_smooth {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ factorProfile x :=
  factorBump.contDiff.contDiffAt.mul ((Real.contDiffAt_log.mpr hx).neg)

private theorem factorProfile_zero {x : ℝ} (hx : 1 ≤ x) : factorProfile x = 0 := by
  have he : factorBump x = 0 := factorBump.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (zero_le_one.trans hx)]
    exact hx)
  rw [factorProfile,he,zero_mul]

private theorem factorProfile_log {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1/2) :
    factorProfile =ᶠ[𝓝 x] -Real.log := by
  have hb : x ∈ Metric.ball (0 : ℝ) factorBump.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx]
    exact hx'
  filter_upwards [factorBump.eventuallyEq_one_of_mem_ball hb] with z hz
  change factorBump z * (-Real.log z) = -Real.log z
  rw [show factorBump z = 1 from hz,one_mul]

/-- At a positive argument below the cutoff the singular terms have a favorable sign. -/
private theorem factorProfile_bound_log {ν rate x y : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (hx : 0 < x) (hsmall : x < 1/2) (hy : y ≤ x) :
    (ν-rate*y)*deriv factorProfile x + y*deriv (deriv factorProfile) x ≤ rate := by
  have he := factorProfile_log hx.le hsmall
  have h₁ : deriv factorProfile x = -x⁻¹ := by
    rw [he.deriv_eq,deriv.neg,Real.deriv_log]
  have h₂ : deriv (deriv factorProfile) x = (x^2)⁻¹ := by
    rw [he.deriv.deriv_eq,show deriv (-Real.log) = -(fun z : ℝ => z⁻¹) from
      funext fun z => by rw [deriv.neg,Real.deriv_log]; rfl,deriv.neg,deriv_inv,neg_neg]
  have hxy : y*x⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr hx.le)).trans_eq
    (mul_inv_cancel₀ hx.ne')
  have hxy₂ : y*(x^2)⁻¹ ≤ x⁻¹ := by
    rw [← inv_pow,pow_two,← mul_assoc]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hx.le) hxy
  rw [h₁,h₂]
  calc
    _ = rate * (y*x⁻¹) + (y*(x^2)⁻¹ - ν*x⁻¹) := by ring
    _ ≤ rate + (x⁻¹ - x⁻¹) := add_le_add (mul_le_of_le_one_right hr.le hxy)
      (sub_le_sub hxy₂ (le_mul_of_one_le_left (inv_nonneg.mpr hx.le) hν.le))
    _ = rate := by ring

/-- On the fixed transition interval all derivatives are continuous. -/
private theorem factorProfile_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, 0 < x → 0 ≤ y → y ≤ x →
      (ν-rate*y)*deriv factorProfile x + y*deriv (deriv factorProfile) x ≤ B := by
  let G (z : ℝ × ℝ) := (ν-rate*z.2)*deriv factorProfile z.1 +
    z.2*deriv (deriv factorProfile) z.1
  have hc : ContinuousOn G (Icc (1/2 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz
    have hg := factorProfile_smooth (show z.1 ≠ 0 from (lt_of_lt_of_le (by norm_num) hz.1.1).ne')
    have h₁ : ContDiffAt ℝ ∞ (deriv factorProfile) z.1 := hg.derivWithin (by simp)
    have h₂ : ContDiffAt ℝ ∞ (deriv (deriv factorProfile)) z.1 := h₁.derivWithin (by simp)
    exact (((continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).mul
      (h₁.continuousAt.comp continuousAt_fst)).add
        (continuousAt_snd.mul (h₂.continuousAt.comp continuousAt_fst))).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max rate M,hr.le.trans (le_max_left _ _),?_⟩
  intro x y hx hy hyx
  rcases lt_or_ge x (1/2) with hx' | hx'
  · exact (factorProfile_bound_log hν hr hx hx' hyx).trans (le_max_left _ _)
  rcases le_or_gt x 1 with hxl | hxl
  · have hb := hM (x,y) ⟨⟨hx',hxl⟩,hy,hyx.trans hxl⟩
    exact ((le_abs_self (G (x,y))).trans hb).trans (le_max_right _ _)
  have he : factorProfile =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_gt_nhds hxl).mono fun _ hz => factorProfile_zero hz.le
  rw [he.deriv_eq,he.deriv.deriv_eq]
  simp only [deriv_const,deriv_const',mul_zero,add_zero]
  exact hr.le.trans (le_max_left _ _)

/-- Cut off the singularity strictly below the argument reached at the boundary. -/
private def factorTruncatedProfile (ε x : ℝ) :=
  factorProfile x * Real.smoothTransition (4*x/ε - 1)

private theorem factorTruncatedProfile_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (factorTruncatedProfile ε) := by
  let a (x : ℝ) := 4*x/ε - 1
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have he : factorTruncatedProfile ε =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ha.continuous.continuousAt.eventually
        (gt_mem_nhds (show a 0 < 0 by simp [a]))] with x hx
      exact (congrArg (factorProfile x * ·) (Real.smoothTransition.zero_of_nonpos hx.le)).trans
        (mul_zero _)
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact (factorProfile_smooth hx).mul (Real.smoothTransition.contDiff.comp ha).contDiffAt

private theorem factorTruncatedProfile_eq {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    factorTruncatedProfile ε =ᶠ[𝓝 x] factorProfile := by
  filter_upwards [eventually_gt_nhds (show ε/2 < x by linarith)] with z hz
  have hb : 1 ≤ 4*z/ε - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hε]
    linarith
  rw [factorTruncatedProfile,Real.smoothTransition.one_of_one_le hb,mul_one]

private theorem factorProfile_range {ε x m : ℝ} (hε : 0 < ε) (hm : -Real.log ε = m)
    (hx : ε ≤ x) (hm₀ : 0 < m) :
    0 ≤ factorProfile x / m ∧ factorProfile x / m ≤ 1 := by
  rcases le_or_gt 1 x with h | h
  · simp [factorProfile_zero h]
  have h₀ := neg_nonneg.mpr (Real.log_nonpos (hε.le.trans hx) h.le)
  refine ⟨div_nonneg (mul_nonneg factorBump.nonneg h₀) hm₀.le,(div_le_one hm₀).mpr ?_⟩
  exact (mul_le_of_le_one_left h₀ factorBump.le_one).trans
    ((neg_le_neg (Real.log_le_log hε hx)).trans_eq hm)

private theorem factorShift_derivs {ε m y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    let f := fun z => factorTruncatedProfile ε (ε+z) / m
    deriv f y = deriv factorProfile (ε+y) / m ∧
    deriv (deriv f) y = deriv (deriv factorProfile) (ε+y) / m := by
  intro f
  have he := factorTruncatedProfile_eq hε (le_add_of_nonneg_right hy)
  have hd : deriv f = fun z => deriv (factorTruncatedProfile ε) (ε+z) / m := by
    funext z
    unfold f
    rw [deriv_div_const,deriv_comp_const_add]
  rw [hd,deriv_div_const,deriv_comp_const_add]
  exact ⟨congrArg (· / m) he.deriv_eq,congrArg (· / m) he.deriv.deriv_eq⟩

/-- Smooth compact tests equal to one at zero, tending to zero at each
positive argument, with an upper bound on the generator decaying as 1/(n+1). -/
theorem exists_factorBarrier {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    ∃ (B : ℝ) (f : ℕ → ℝ → ℝ), 0 ≤ B ∧
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
        (∀ y : ℝ, 0 ≤ y → 0 ≤ f n y ∧ f n y ≤ 1) ∧
        (∀ y : ℝ, 0 ≤ y → (ν-rate*y)*deriv (f n) y + y*deriv (deriv (f n)) y ≤
          B/((n:ℝ)+1)) ∧ 1 ≤ f n 0) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n => f n y) atTop (𝓝 0) := by
  obtain ⟨B,hB,hG⟩ := factorProfile_bound hν hr
  let m (n : ℕ) := (n : ℝ) + 1
  let ε (n : ℕ) := Real.exp (-m n)
  let f (n : ℕ) (y : ℝ) := factorTruncatedProfile (ε n) (ε n+y) / m n
  have hm (n : ℕ) : 0 < m n := by unfold m; positivity
  have hε (n : ℕ) : 0 < ε n := Real.exp_pos _
  have hlog (n : ℕ) : -Real.log (ε n) = m n := by simp only [ε,Real.log_exp,neg_neg]
  have he (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : f n y = factorProfile (ε n+y) / m n :=
    congrArg (· / m n) (factorTruncatedProfile_eq (hε n) (le_add_of_nonneg_right hy)).eq_of_nhds
  refine ⟨B,f,hB,?_,?_⟩
  · intro n
    refine ⟨((factorTruncatedProfile_smooth (ε n)).comp (contDiff_const.add contDiff_id)).div_const _,
      ?_,?_,?_,?_⟩
    · have hp : HasCompactSupport factorProfile :=
        factorBump.hasCompactSupport.mul_right (f' := fun x => -Real.log x)
      have ht : HasCompactSupport (factorTruncatedProfile (ε n)) :=
        hp.mul_right (f' := fun x => Real.smoothTransition (4*x/ε n - 1))
      simp only [f,div_eq_mul_inv]
      exact
        (ht.comp_homeomorph (Homeomorph.addLeft (ε n))).mul_right (f' := fun _ => (m n)⁻¹)
    · intro y hy
      rw [he n hy]
      exact factorProfile_range (hε n) (hlog n) (le_add_of_nonneg_right hy) (hm n)
    · intro y hy
      obtain ⟨hd,hdd⟩ := factorShift_derivs (m := m n) (hε n) hy
      change (ν-rate*y)*deriv (f n) y + y*deriv (deriv (f n)) y ≤ B/m n
      change deriv (f n) y = _ at hd
      change deriv (deriv (f n)) y = _ at hdd
      rw [hd,hdd,← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (hG _ _ (add_pos_of_pos_of_nonneg (hε n) hy) hy
        (le_add_of_nonneg_left (hε n).le)) (hm n).le
    · have he₂ : ε n ≤ 1/2 := by
        unfold ε
        rw [Real.exp_neg,← one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        exact (show 2 ≤ m n + 1 by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]).trans
          (Real.add_one_le_exp _)
      have hb : factorBump (ε n) = 1 := factorBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos (hε n)]
        exact he₂)
      rw [he n le_rfl,add_zero,factorProfile,hb,one_mul,hlog,div_self (hm n).ne']
  intro y hy
  have htop : Tendsto m atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
  have hc : Tendsto (fun n => factorProfile (ε n+y)) atTop (𝓝 (factorProfile y)) :=
    (factorProfile_smooth hy.ne').continuousAt.tendsto.comp
      (by simpa only [zero_add] using hε₀.add_const y)
  simp_rw [he _ hy.le]
  exact hc.div_atTop htop

end

end DufetelleMath.Analysis
