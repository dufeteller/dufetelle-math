/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FactorBarrier

/-! Compact barriers shared by square-root diffusions with varying coefficients. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

open private factorBump factorProfile factorProfile_smooth factorProfile_zero factorProfile_log
  factorTruncatedProfile factorTruncatedProfile_smooth factorTruncatedProfile_eq
  factorProfile_range factorShift_derivs from Foundations.Analysis.FactorBarrier

private theorem varying_profile_log {A B D x y b d : ℝ} (hD : 0 ≤ D)
    (hA : D ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (hsmall : x < 1/2)
    (hy : y ≤ x) (hb : A-B*y ≤ b) (hd : d ≤ D*y) :
    b*deriv factorProfile x + d*deriv (deriv factorProfile) x ≤ B := by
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
  have hu : d*(x^2)⁻¹ ≤ A*x⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (x^2)⁻¹)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxy₂ hD).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))
  have hl := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hx.le)
  linarith only [hu,hl,mul_le_of_le_one_right hB hxy]

private theorem varying_profile_bound {A M B D : ℝ} (hD : 0 ≤ D)
    (hA : D ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y b d : ℝ, 0 < x → 0 ≤ y → y ≤ x →
      A-B*y ≤ b → b ≤ M+B*y → 0 ≤ d → d ≤ D*y →
      b*deriv factorProfile x + d*deriv (deriv factorProfile) x ≤ C := by
  let G (z : ℝ × ℝ × ℝ) := z.2.1*deriv factorProfile z.1 +
    z.2.2*deriv (deriv factorProfile) z.1
  have hc : ContinuousOn G (Icc (1/2 : ℝ) 1 ×ˢ Icc (A-B) (M+B) ×ˢ Icc 0 D) := by
    intro z hz
    have hg := factorProfile_smooth (show z.1 ≠ 0 from (lt_of_lt_of_le (by norm_num) hz.1.1).ne')
    have h₁ : ContDiffAt ℝ ∞ (deriv factorProfile) z.1 := hg.derivWithin (by simp)
    have h₂ : ContDiffAt ℝ ∞ (deriv (deriv factorProfile)) z.1 := h₁.derivWithin (by simp)
    exact ((continuousAt_snd.fst.mul (h₁.continuousAt.comp continuousAt_fst)).add
        (continuousAt_snd.snd.mul (h₂.continuousAt.comp continuousAt_fst))).continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max B K,hB.trans (le_max_left _ _),?_⟩
  intro x y b d hx _ hy hb hbm hd hdy
  rcases lt_or_ge x (1/2) with hx' | hx'
  · exact (varying_profile_log hD hA hB hx hx' hy hb hdy).trans (le_max_left _ _)
  rcases le_or_gt x 1 with hxl | hxl
  · have e := mul_le_of_le_one_right hB (hy.trans hxl)
    have hk := hK (x,b,d) ⟨⟨hx',hxl⟩,⟨(sub_le_sub_left e A).trans hb,
      hbm.trans (add_le_add le_rfl e)⟩,hd,hdy.trans (mul_le_of_le_one_right hD (hy.trans hxl))⟩
    exact ((le_abs_self (G (x,b,d))).trans hk).trans (le_max_right _ _)
  have he : factorProfile =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_gt_nhds hxl).mono fun _ hz => factorProfile_zero hz.le
  rw [he.deriv_eq,he.deriv.deriv_eq]
  simp only [deriv_const,deriv_const',mul_zero,add_zero]
  exact hB.trans (le_max_left _ _)

/-- The same compact tests work simultaneously for all drifts between
the two affine bounds and all diffusion terms up to the Feller threshold.
Here d is half the instantaneous variance, including the factor y. -/
theorem exists_uniformFactorBarrier {A B D : ℝ} (M : ℝ) (hD : 0 ≤ D)
    (hA : D ≤ A) (hB : 0 ≤ B) :
    ∃ (C : ℝ) (f : ℕ → ℝ → ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
        (∀ y : ℝ, 0 ≤ y → 0 ≤ f n y ∧ f n y ≤ 1) ∧
        (∀ y b d : ℝ, 0 ≤ y → A-B*y ≤ b → b ≤ M+B*y → 0 ≤ d → d ≤ D*y →
          b*deriv (f n) y + d*deriv (deriv (f n)) y ≤ C/((n:ℝ)+1)) ∧ 1 ≤ f n 0) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n => f n y) atTop (𝓝 0) := by
  obtain ⟨C,hC,hG⟩ := varying_profile_bound (M := M) hD hA hB
  let m (n : ℕ) := (n : ℝ) + 1
  let ε (n : ℕ) := Real.exp (-m n)
  let f (n : ℕ) (y : ℝ) := factorTruncatedProfile (ε n) (ε n+y) / m n
  have hm (n : ℕ) : 0 < m n := by unfold m; positivity
  have hε (n : ℕ) : 0 < ε n := Real.exp_pos _
  have hlog (n : ℕ) : -Real.log (ε n) = m n := by simp only [ε,Real.log_exp,neg_neg]
  have he (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : f n y = factorProfile (ε n+y) / m n :=
    congrArg (· / m n) (factorTruncatedProfile_eq (hε n) (le_add_of_nonneg_right hy)).eq_of_nhds
  refine ⟨C,f,hC,?_,?_⟩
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
    · intro y b d hy hb hbm hd₀ hdy
      obtain ⟨hd,hdd⟩ := factorShift_derivs (m := m n) (hε n) hy
      change b*deriv (f n) y + d*deriv (deriv (f n)) y ≤ C/m n
      change deriv (f n) y = _ at hd
      change deriv (deriv (f n)) y = _ at hdd
      rw [hd,hdd,← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (hG _ _ _ _ (add_pos_of_pos_of_nonneg (hε n) hy) hy
        (le_add_of_nonneg_left (hε n).le) hb hbm hd₀ hdy) (hm n).le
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

end DufetelleMath.Analysis
