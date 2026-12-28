/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The OU squared-radius lift, its CIR generator, and price–factor
marginal identities. -/

open MeasureTheory Function Set

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- The radial coordinate of the finite-dimensional OU lift. -/
def cirRadialSquare {J : Type*} [Fintype J] (z : J → ℝ) : ℝ :=
  ∑ j, (z j)^2

private theorem cirRadialSquare_update {J : Type*} [Fintype J] [DecidableEq J]
    (z : J → ℝ) (j : J) (r : ℝ) :
    cirRadialSquare (Function.update z j r) =
      (∑ i ∈ Finset.univ.erase j, (z i)^2) + r^2 := by
  unfold cirRadialSquare
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The first two coordinate derivatives of a scalar test lifted through
the squared-radius map. -/
theorem cirRadialSquare_test_derivatives {J : Type*} [Fintype J] [DecidableEq J]
    (z : J → ℝ) (j : J) (f f₁ f₂ : ℝ → ℝ)
    (hf : ∀ r, HasDerivAt f (f₁ r) r) (hf₁ : ∀ r, HasDerivAt f₁ (f₂ r) r) :
    let y := cirRadialSquare z
    let F := fun r => f (cirRadialSquare (Function.update z j r))
    deriv F (z j) = 2*z j*f₁ y ∧
      deriv (deriv F) (z j) = 2*f₁ y + 4*(z j)^2*f₂ y := by
  intro y F
  let X := fun r => cirRadialSquare (Function.update z j r)
  have hX (r : ℝ) : HasDerivAt X (2*r) r := by
    have hPow : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
      simpa using (hasDerivAt_id r).fun_pow 2
    have h := hPow.const_add (∑ i ∈ Finset.univ.erase j, (z i)^2)
    have he : X = fun t => (∑ i ∈ Finset.univ.erase j, (z i)^2) + t^2 :=
      funext (cirRadialSquare_update z j)
    rw [he]
    exact h
  have hF (r : ℝ) : HasDerivAt F (f₁ (X r)*(2*r)) r := (hf (X r)).comp r (hX r)
  have hD : deriv F = fun r => f₁ (X r)*(2*r) := funext fun r => (hF r).deriv
  have hD₂ : HasDerivAt (fun r => f₁ (X r)*(2*r))
      (f₂ (X (z j))*(2*z j)*(2*z j)+f₁ (X (z j))*2) (z j) := by
    have h := ((hf₁ (X (z j))).comp (z j) (hX (z j))).mul ((hasDerivAt_id (z j)).const_mul (2:ℝ))
    convert h using 1
    · funext r
      rfl
    · simp only [Function.comp_apply,id_eq,mul_one]
  have hx : X (z j) = y := by simp [X,y,Function.update_eq_self]
  refine ⟨?_,?_⟩
  · simp only [hD,hx]
    ring
  · rw [hD,hD₂.deriv,hx]
    ring

/-- The radial projection sends the generator with OU mean reversion
κ/2 and volatility ξ/2 to the CIR generator. The shape term of the
drift is d ξ²/4. -/
theorem cirRadialSquare_OU_generator {J : Type*} [Fintype J] [DecidableEq J]
    (z : J → ℝ) (f f₁ f₂ : ℝ → ℝ)
    (hf : ∀ r, HasDerivAt f (f₁ r) r) (hf₁ : ∀ r, HasDerivAt f₁ (f₂ r) r)
    {κ ξ θ : ℝ} (hShape : κ*θ = (Fintype.card J : ℝ)*ξ^2/4) :
    let y := cirRadialSquare z
    let F := fun j r => f (cirRadialSquare (Function.update z j r))
    (∑ j, ((-(κ/2)*z j)*deriv (F j) (z j) +
      (ξ^2/8)*deriv (deriv (F j)) (z j))) =
      κ*(θ-y)*f₁ y + (ξ^2*y/2)*f₂ y := by
  intro y F
  have hFirst (j : J) : deriv (F j) (z j) = 2*z j*f₁ y :=
    (cirRadialSquare_test_derivatives z j f f₁ f₂ hf hf₁).1
  have hSecond (j : J) : deriv (deriv (F j)) (z j) = 2*f₁ y + 4*(z j)^2*f₂ y :=
    (cirRadialSquare_test_derivatives z j f f₁ f₂ hf hf₁).2
  simp_rw [hFirst,hSecond]
  have he (j : J) :
      -(κ/2)*z j*(2*z j*f₁ y) + ξ^2/8*(2*f₁ y+4*(z j)^2*f₂ y) =
        (-κ*f₁ y+ξ^2/2*f₂ y)*(z j)^2+(ξ^2/4)*f₁ y := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (-κ*f₁ y+ξ^2/2*f₂ y)*y + (ξ^2/4)*((Fintype.card J : ℝ)*f₁ y) = _
  rw [show κ*(θ-y)*f₁ y = (κ*θ)*f₁ y-κ*y*f₁ y by ring,hShape]
  ring

/-- Under the squared-radius map the sum of the coordinate quadratic
variation contributions is the CIR coefficient exactly. -/
theorem cirRadialSquare_quadratic_variation {J : Type*} [Fintype J] (z : J → ℝ) (ξ : ℝ) :
    (∑ j, (ξ*z j)^2) = ξ^2*cirRadialSquare z := by
  simp_rw [mul_pow,← Finset.mul_sum]
  rfl

/-- The radial projection leaves the price marginal and every
price-restricted variance moment unchanged. -/
theorem cirRadialSquare_map_preserves_marginal_and_moment
    {X J : Type*} [MeasurableSpace X] [Fintype J] (μ : Measure (X × (J → ℝ)))
    (v : ℝ → ℝ) (hv : Measurable v) :
    let m := fun p : X × (J → ℝ) => (p.1,cirRadialSquare p.2)
    let ν := μ.map m
    ν.map Prod.fst = μ.map Prod.fst ∧
    ∀ s : Set X, MeasurableSet s →
      (∫ p in Prod.fst ⁻¹' s, v p.2 ∂ν) =
        ∫ p in Prod.fst ⁻¹' s, v (cirRadialSquare p.2) ∂μ := by
  intro m ν
  have hR : Measurable (cirRadialSquare (J := J)) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).pow_const 2
  have hm : Measurable m := measurable_fst.prodMk (hR.comp measurable_snd)
  refine ⟨?_,fun s hs => ?_⟩
  · change (μ.map m).map Prod.fst = _
    rw [Measure.map_map measurable_fst hm]
    rfl
  · exact setIntegral_map (measurable_fst hs) (hv.comp measurable_snd).aestronglyMeasurable hm.aemeasurable

/-- The bounded CIR variance profile used in the radial example is
strictly positive for a perturbation of amplitude less than one, and
its weighted first derivative is globally bounded at the CIR boundary. -/
theorem cirRadialSquare_exponential_variance_profile {ε y : ℝ} (hε : |ε| < 1) (hy : 0 ≤ y) :
    let v := fun r : ℝ => 1+ε*Real.exp (-r)
    0 < 1-|ε| ∧ 1-|ε| ≤ v y ∧ v y ≤ 1+|ε| ∧ |y*deriv v y| ≤ |ε| := by
  intro v
  have hExp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hA : |ε*Real.exp (-y)| ≤ |ε| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hExp (abs_nonneg ε)).trans_eq (mul_one _)
  have hD : deriv v y = -(ε*Real.exp (-y)) := by
    have hd : HasDerivAt v (-(ε*Real.exp (-y))) y := by
      have hn : HasDerivAt (fun r : ℝ => -r) (-1) y := by
        simpa only [neg_one_mul,id_eq,mul_one] using (hasDerivAt_id y).const_mul (-1:ℝ)
      simpa only [v,mul_neg,mul_one] using ((hn.exp.const_mul ε).const_add 1)
    exact hd.deriv
  refine ⟨sub_pos.mpr hε,?_,?_,?_⟩
  · dsimp only [v]
    linarith [(abs_le.mp hA).1]
  · dsimp only [v]
    linarith [(abs_le.mp hA).2]
  · rw [hD,abs_mul,abs_neg,abs_mul,abs_of_nonneg hy,abs_of_pos (Real.exp_pos _)]
    have hY : y*Real.exp (-y) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp y])
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hY (abs_nonneg ε)).trans_eq (mul_one _)

/-- A lift of dimension at least three lies strictly above the
CIR shape threshold one. -/
theorem cirRadialSquare_shape_gt_one {J : Type*} [Fintype J] (hJ : 3 ≤ Fintype.card J)
    {κ ξ θ : ℝ} (hξ : ξ ≠ 0) (hShape : κ*θ = (Fintype.card J : ℝ)*ξ^2/4) :
    2*κ*θ/ξ^2 = (Fintype.card J : ℝ)/2 ∧ 1 < 2*κ*θ/ξ^2 := by
  have hEq : 2*κ*θ/ξ^2 = (Fintype.card J : ℝ)/2 := by
    rw [mul_assoc,hShape]
    field_simp
    norm_num
  have hd : (3:ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  exact ⟨hEq,hEq ▸ (by linarith : 1 < (Fintype.card J : ℝ)/2)⟩

end DufetelleMath.MathematicalFinance
