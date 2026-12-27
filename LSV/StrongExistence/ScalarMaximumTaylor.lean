/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumDirectionalDerivatives
import LSV.StrongExistence.ContinuousMartingaleExpectedTaylor
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The cubic Taylor remainder for the tested smooth maximum, uniformly
on each rectangle on which the two positions have been stopped. -/

open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

private noncomputable def lastDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ := fderiv ℝ f z (0,1)

private theorem lastDerivative_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} (hf : Differentiable ℝ f) (p : E) (s : ℝ) :
    deriv (fun r => f (p,r)) s = lastDerivative f (p,s) := by
  have hh := (hf (p,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  exact hh.deriv

private theorem lastDerivative_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {m n : WithTop ENat} (hf : ContDiff ℝ n f) (hmn : m+1 ≤ n) :
    ContDiff ℝ m (lastDerivative f) := by
  exact (hf.fderiv_right hmn).clm_apply contDiff_const

/-- Uniform second-order expansion of the smooth test of the maximum,
with a remainder of order three in the two scalar increments. -/
theorem smoothScalarMaximum_test_taylor
    (ε : ℝ) (hε : 0 < ε) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x' y' : ℝ,
      |x| ≤ R → |y| ≤ R → |x'| ≤ R → |y'| ≤ R →
      let u := x'-x
      let v := y'-y
      let M := smoothScalarMaximum ε x y
      let W := smoothScalarMaximumWeight ε x y
      let d := W*u+(1-W)*v
      |φ (smoothScalarMaximum ε x' y') - φ M - deriv φ M*d -
        (deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(u-v)^2/4 +
          deriv (deriv φ) M*d^2/2)| ≤ C*(|u|+|v|)^3 := by
  let F : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun z => φ (smoothScalarMaximum ε
    (z.1.1.1+z.2*z.1.2.1) (z.1.1.2+z.2*z.1.2.2))
  have hFa : ContDiff ℝ 3 F := by
    have hs := smoothAbsolute_contDiff_order ε hε 3
    have hφ₃ : ContDiff ℝ 3 φ := hφ.of_le (by simp)
    dsimp only [F,smoothScalarMaximum]
    fun_prop
  have hFb : ContDiff ℝ 2 (lastDerivative F) :=
    lastDerivative_contDiff hFa (by norm_num)
  have hFc : ContDiff ℝ 1 (lastDerivative (lastDerivative F)) :=
    lastDerivative_contDiff hFb (by norm_num)
  have hFd : ContDiff ℝ 0 (lastDerivative (lastDerivative (lastDerivative F))) :=
    lastDerivative_contDiff hFc (by norm_num)
  let K : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := ((Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) ×ˢ
    Icc (-(4*R)) (4*R)
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hK.image hFd.continuous).isBounded.exists_norm_le
  refine ⟨max C 0 / 6,by positivity,?_⟩
  intro x y x' y' hx hy hx' hy' u v M W d
  let e := |u|+|v|
  have he₀ : 0 ≤ e := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases he : e = 0
  · have hu₀ : u = 0 := abs_eq_zero.mp (by dsimp [e] at he; linarith only [he,abs_nonneg v,abs_nonneg u])
    have hv₀ : v = 0 := abs_eq_zero.mp (by dsimp [e] at he; linarith only [he,abs_nonneg v,abs_nonneg u])
    have hX : x'=x := sub_eq_zero.mp hu₀
    have hY : y'=y := sub_eq_zero.mp hv₀
    simp [hX,hY,M,d,hu₀,hv₀]
  have he₁ : 0 < e := lt_of_le_of_ne he₀ (Ne.symm he)
  let a := u/e
  let b := v/e
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((x,y),(a,b))
  let f := fun r => F (p,r)
  have ha : |a| ≤ 1 := by
    rw [abs_div,abs_of_pos he₁,div_le_one he₁]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hb : |b| ≤ 1 := by
    rw [abs_div,abs_of_pos he₁,div_le_one he₁]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hfe : ContDiff ℝ 3 f := hFa.comp (contDiff_const.prodMk contDiff_id)
  have hfa : deriv f = fun r => lastDerivative F (p,r) :=
    funext (lastDerivative_slice (hFa.differentiable (by norm_num)) p)
  have hfb : deriv (deriv f) = fun r => lastDerivative (lastDerivative F) (p,r) := by
    rw [hfa]
    exact funext (lastDerivative_slice (hFb.differentiable (by norm_num)) p)
  have hfc : iteratedDeriv 3 f = fun r => lastDerivative (lastDerivative (lastDerivative F)) (p,r) := by
    rw [iteratedDeriv_succ (n := 2),iteratedDeriv_succ (n := 1),iteratedDeriv_one,hfb]
    exact funext (lastDerivative_slice (hFc.differentiable (by norm_num)) p)
  have hce (r : ℝ) (hr : r ∈ Icc (-(4*R)) (4*R)) : |iteratedDeriv 3 f r| ≤ max C 0 := by
    rw [hfc,← Real.norm_eq_abs]
    exact (hC _ ⟨(p,r),⟨⟨⟨abs_le.mp hx,abs_le.mp hy⟩,⟨abs_le.mp ha,abs_le.mp hb⟩⟩,hr⟩,rfl⟩).trans
      (le_max_left _ _)
  have heR : e ≤ 4*R := (add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by linarith)
  have hz : (0 : ℝ) ∈ Icc (-(4*R)) (4*R) := ⟨by linarith,by linarith⟩
  have hmem : e ∈ Icc (-(4*R)) (4*R) := ⟨by linarith,heR⟩
  have h := taylor_quadratic_remainder_bound f hfe hce hz hmem
  have hF₀ : f 0 = φ M := by simp [f,F,p,M]
  have haa : e*a = u := by dsimp [a]; field_simp
  have hbb : e*b = v := by dsimp [b]; field_simp
  have hF₁ : f e = φ (smoothScalarMaximum ε x' y') := by
    change φ (smoothScalarMaximum ε (x+e*a) (y+e*b)) = _
    rw [haa,hbb]
    dsimp only [u,v]
    rw [add_sub_cancel,add_sub_cancel]
  have hx₀ := smoothScalarMaximum_test_directional_first ε x y a b hε φ hφ
  have hxx := smoothScalarMaximum_test_directional_second ε x y a b hε φ hφ
  change deriv f 0 = deriv φ M*(W*a+(1-W)*b) at hx₀
  change deriv (deriv f) 0/2 = deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(a-b)^2/4 +
    deriv (deriv φ) M*(W*a+(1-W)*b)^2/2 at hxx
  rw [hF₀,hF₁,hx₀,hxx,sub_zero,abs_of_nonneg he₀] at h
  have hlin : deriv φ M*(W*a+(1-W)*b)*e = deriv φ M*d := by
    dsimp [d]
    calc
      _ = deriv φ M*(W*(e*a)+(1-W)*(e*b)) := by ring
      _ = _ := by rw [haa,hbb]
  have hquad₁ : (a-b)^2*e^2 = (u-v)^2 := by rw [← mul_pow,mul_comm (a-b) e,mul_sub,haa,hbb]
  have hquad₂ : (W*a+(1-W)*b)^2*e^2 = d^2 := by
    rw [← mul_pow,add_mul]
    congr 1
    calc
      _ = W*(e*a)+(1-W)*(e*b) := by ring
      _ = _ := by rw [haa,hbb]
  rw [hlin] at h
  have hscale : deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(a-b)^2/4*e^2 +
      deriv (deriv φ) M*(W*a+(1-W)*b)^2/2*e^2 =
      deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(u-v)^2/4 +
        deriv (deriv φ) M*d^2/2 := by
    calc
      _ = deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*((a-b)^2*e^2)/4 +
          deriv (deriv φ) M*((W*a+(1-W)*b)^2*e^2)/2 := by ring
      _ = _ := by rw [hquad₁,hquad₂]
  have hs : (deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(a-b)^2/4 +
      deriv (deriv φ) M*(W*a+(1-W)*b)^2/2)*e^2 =
      deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(u-v)^2/4 +
        deriv (deriv φ) M*d^2/2 := by
    simpa only [add_mul] using hscale
  rw [hs] at h
  exact h

end LSV
