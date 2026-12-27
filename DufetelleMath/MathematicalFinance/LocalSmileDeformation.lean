/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Compactly supported smile tests and globally invertible
spot deformations. -/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The spatial generator test used for the smile deformation. -/
noncomputable def smileGeneratorTest (φ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => deriv (deriv φ) x-deriv φ x

/-- Compact support of the payoff confines the generator test to the
same spatial region. -/
theorem smileGeneratorTest_support_subset (φ : ℝ → ℝ) :
    tsupport (smileGeneratorTest φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x h
  by_contra hx
  have hd : x ∉ tsupport (deriv φ) := fun h => hx (tsupport_deriv_subset h)
  have he : x ∉ Function.support (deriv φ) := fun h => hx (support_deriv_subset h)
  have hf : x ∉ Function.support (deriv (deriv φ)) := fun h => hd (support_deriv_subset h)
  have e₁ : deriv φ x = 0 := not_not.mp he
  have e₂ : deriv (deriv φ) x = 0 := not_not.mp hf
  exact h (by rw [smileGeneratorTest,e₁,e₂,sub_zero])

/-- A nonzero compact smooth payoff cannot lie in the kernel of
the smile generator (partial_{xx}-partial_x). -/
theorem smileGeneratorTest_ne_zero {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hSupp : HasCompactSupport φ) (hne : φ ≠ 0) :
    smileGeneratorTest φ ≠ 0 := by
  intro hz
  let u := fun x : ℝ => Real.exp (-x)*deriv φ x
  have hu (x : ℝ) : HasDerivAt u 0 x := by
    have h₁ : deriv (deriv φ) x = deriv φ x := by
      have h := congrFun hz x
      change deriv (deriv φ) x-deriv φ x = 0 at h
      exact sub_eq_zero.mp h
    have h := ((hasDerivAt_id x).neg.exp).mul (hφ' x).hasDerivAt
    convert h using 1
    · rfl
    · simp only [h₁]
      ring
  have hUc (x y : ℝ) : u x = u y :=
    is_const_of_deriv_eq_zero (fun z => (hu z).differentiableAt) (fun z => (hu z).deriv) x y
  have hBound : BddAbove (tsupport φ) := hSupp.bddAbove
  obtain ⟨b,hb⟩ := hBound
  have hOutside : b+1 ∉ tsupport φ := by
    intro h
    linarith only [hb h]
  have hDerivOutside : deriv φ (b+1) = 0 :=
    not_not.mp (fun h => hOutside (support_deriv_subset h))
  have hφOutside : φ (b+1) = 0 :=
    not_not.mp (fun h => hOutside (subset_closure h))
  have hAll (x : ℝ) : deriv φ x = 0 := by
    have h := hUc x (b+1)
    change Real.exp (-x)*deriv φ x = Real.exp (-(b+1))*deriv φ (b+1) at h
    rw [hDerivOutside,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  apply hne
  funext x
  exact (is_const_of_deriv_eq_zero hφ hAll x (b+1)).trans hφOutside

/-- The integrated smile profile has a direct primitive in terms of
the payoff and its first derivative. -/
theorem integral_smileGeneratorTest_eq {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hCont : Continuous (deriv (deriv φ))) (x : ℝ) :
    (∫ z in 0..x, smileGeneratorTest φ z) =
      (deriv φ x-φ x)-(deriv φ 0-φ 0) := by
  have hD (z : ℝ) : HasDerivAt (fun r => deriv φ r-φ r) (smileGeneratorTest φ z) z :=
    (hφ' z).hasDerivAt.sub (hφ z).hasDerivAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hD t) ((hCont.sub hφ'.continuous).intervalIntegrable 0 x)

private theorem bijective_of_deriv_ge_of_bounded_displacement
    {f : ℝ → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hD : ∀ x, δ ≤ deriv f x) (hM : ∀ x, |f x-x| ≤ M) :
    Function.Bijective f := by
  have hMono := strictMono_of_deriv_pos fun x => hδ.trans_le (hD x)
  have hCont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (differentiableAt_of_deriv_ne_zero (hδ.trans_le (hD x)).ne').continuousAt
  have hM₀ := (abs_nonneg (f 0-0)).trans (hM 0)
  refine ⟨hMono.injective,?_⟩
  intro y
  let a := y-(M+1)
  let b := y+(M+1)
  have hab : a ≤ b := by dsimp only [a,b]; linarith only [hM₀]
  have ha : f a ≤ y := by
    have h := (abs_le.mp (hM a)).2
    dsimp only [a] at h
    linarith only [h]
  have hb : y ≤ f b := by
    have h := (abs_le.mp (hM b)).1
    dsimp only [b] at h
    linarith only [h]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hCont.continuousOn ⟨ha,hb⟩
  exact ⟨x,hx⟩

/-- The finite spot deformation built from time cutoffs and primitives
of the smile tests. -/
noncomputable def smileSpotDeformation {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (e H : ι → ℝ → ℝ) (t x : ℝ) : ℝ :=
  x+∑ i, θ i*e i t*H i x

/-- When all cutoffs vanish the transformation is the identity, so
the observation coordinates can be held fixed. -/
theorem smileSpotDeformation_eq_id_at_observation {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (e H : ι → ℝ → ℝ) {t : ℝ} (he : ∀ i, e i t = 0) :
    smileSpotDeformation θ e H t = id := by
  funext x
  simp [smileSpotDeformation,he]

/-- The derivative is positive and bounded near the reference
deformation. Bounded primitives then give a global spatial inverse. -/
theorem smileSpotDeformation_bijective {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (e H h : ι → ℝ → ℝ) (U W : ι → ℝ) (t : ℝ)
    (hDiff : ∀ i x, HasDerivAt (H i) (h i x) x)
    (hH : ∀ i x, |H i x| ≤ U i) (hh : ∀ i x, |h i x| ≤ W i)
    (hθ : (∑ i, |θ i*e i t| * W i) ≤ (1:ℝ)/2) :
    Function.Bijective (smileSpotDeformation θ e H t) ∧
      ∀ x, (1:ℝ)/2 ≤ deriv (smileSpotDeformation θ e H t) x ∧
        deriv (smileSpotDeformation θ e H t) x ≤ 3/2 := by
  have hD (x : ℝ) : HasDerivAt (smileSpotDeformation θ e H t)
      (1+∑ i, θ i*e i t*h i x) x :=
    (hasDerivAt_id x).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hDiff i x).const_mul (θ i*e i t))
  have hB (F : ι → ℝ → ℝ) (A : ι → ℝ) (hF : ∀ i x, |F i x| ≤ A i) (x : ℝ) :
      |∑ i, θ i*e i t*F i x| ≤ ∑ i, |θ i*e i t| * A i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF i x) (abs_nonneg _)
  have hSides (x : ℝ) : (1:ℝ)/2 ≤ deriv (smileSpotDeformation θ e H t) x ∧
      deriv (smileSpotDeformation θ e H t) x ≤ 3/2 := by
    rw [(hD x).deriv]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((hB h W hh x).trans hθ)
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  refine ⟨bijective_of_deriv_ge_of_bounded_displacement (by norm_num) (fun x => (hSides x).1)
    (M := ∑ i, |θ i*e i t| * U i) (fun x => ?_),hSides⟩
  simpa only [smileSpotDeformation,add_sub_cancel_left] using hB H U hH x

/-- The primitive of the smile generator, anchored at zero. -/
noncomputable def smileGeneratorPrimitive (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv φ x-φ x)-(deriv φ 0-φ 0)

private theorem smile_abs_bound_of_compactSupport {f : ℝ → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact ⟨B,fun x => by simpa only [Real.norm_eq_abs] using hB (mem_range_self x)⟩

/-- Compact payoff profiles yield bounded primitives and bounded
generator tests. The derivative of the primitive is the exact test. -/
theorem smileGeneratorPrimitive_bounds {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hCont : Continuous (deriv (deriv φ))) (hSupp : HasCompactSupport φ) :
    ∃ U W : ℝ, 0 ≤ W ∧ (∀ x, |smileGeneratorPrimitive φ x| ≤ U) ∧
      (∀ x, |smileGeneratorTest φ x| ≤ W) ∧
      ∀ x, HasDerivAt (smileGeneratorPrimitive φ) (smileGeneratorTest φ x) x := by
  have hT : HasCompactSupport (smileGeneratorTest φ) :=
    hSupp.mono' (subset_closure.trans (smileGeneratorTest_support_subset φ))
  obtain ⟨W,hW⟩ := smile_abs_bound_of_compactSupport (hCont.sub hφ'.continuous) hT
  obtain ⟨B,hB⟩ := smile_abs_bound_of_compactSupport (hφ'.continuous.sub hφ.continuous)
    (hSupp.deriv.sub hSupp)
  refine ⟨B+|deriv φ 0-φ 0|,W,(abs_nonneg _).trans (hW 0),?_,hW,?_⟩
  · intro x
    exact (abs_sub _ _).trans (add_le_add_left (hB x) _)
  · intro x
    exact ((hφ' x).hasDerivAt.sub (hφ x).hasDerivAt).sub_const _

/-- The explicit geometric derivative at the inverse coordinate
defines the spot-dependent leverage multiplier. -/
noncomputable def smileSpotMultiplier {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (e H : ι → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (smileSpotDeformation θ e H t) (Function.invFun (smileSpotDeformation θ e H t) x)

/-- Compact payoff profiles and bounded cutoffs admit a common
positive parameter radius for global inversion at every time.
Within that radius the spot multiplier takes values in ([1/2,3/2]). -/
theorem smileSpotDeformation_compact_profiles {ι : Type*} [Fintype ι]
    (φ e : ι → ℝ → ℝ) (hφ : ∀ i, Differentiable ℝ (φ i))
    (hφ' : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hCont : ∀ i, Continuous (deriv (deriv (φ i))))
    (hSupp : ∀ i, HasCompactSupport (φ i)) (he : ∀ i t, |e i t| ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ι → ℝ, ‖θ‖ ≤ ε →
      ∀ t, Function.Bijective (smileSpotDeformation θ e (fun i => smileGeneratorPrimitive (φ i)) t) ∧
        ∀ x, smileSpotMultiplier θ e (fun i => smileGeneratorPrimitive (φ i)) t x ∈ Icc (1/2) (3/2) := by
  choose U W hW hU hTest hDiff using fun i =>
    smileGeneratorPrimitive_bounds (hφ i) (hφ' i) (hCont i) (hSupp i)
  let C := ∑ i, W i
  let ε := 1/(2*(1+C))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hW i
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro θ hθ t
  have hBound : (∑ i, |θ i*e i t| * W i) ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ i, ε*W i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h := (show |θ i| ≤ ‖θ‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm θ i).trans hθ
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (he i t)).trans h) (hW i)
      _ = ε*C := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div,one_mul]
        apply (div_le_iff₀ (by positivity : 0 < 2*(1+C))).2
        linarith only [hC]
  obtain ⟨hBij,hDeriv⟩ := smileSpotDeformation_bijective θ e
    (fun i => smileGeneratorPrimitive (φ i)) (fun i => smileGeneratorTest (φ i)) U W t hDiff hU hTest hBound
  exact ⟨hBij,fun x => hDeriv (Function.invFun
    (smileSpotDeformation θ e (fun i => smileGeneratorPrimitive (φ i)) t) x)⟩

end DufetelleMath.MathematicalFinance
