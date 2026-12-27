/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakVectorPriceJetProductTests
import Foundations.Analysis.BochnerSquareSections
import Foundations.Analysis.BinomialPriceProductBudget
import Foundations.MeasureTheory.JointFibreRepresentative
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Bounded measurable scalar coefficients acting on nested Bochner square spaces. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {τ μ : Measure ℝ} [SFinite τ] [SFinite μ]
local notation "V" => (Lp (Lp E 2 μ) 2 τ : Type _)

omit [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] [SFinite τ] in
private theorem memLp_joint_of_square (u : V) {f : ℝ × ℝ → E} (hf : StronglyMeasurable f)
    (he : ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[μ] u t) : MemLp f 2 (τ.prod μ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  change eLpNorm f 2 (τ.prod μ) < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat,lintegral_prod_enorm_pow_two_eq_lp_sections u f hf.measurable.aemeasurable he]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) enorm_lt_top.ne).ne

/-- A jointly measurable multiplier bounded at almost every time and every price
acts on the nested Bochner square space, with the original multiplier bound. -/
theorem exists_measurableScalarMul_bochnerSquare (b : ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ => b z.1 z.2)) {B : ℝ}
    (hb : ∀ᵐ t ∂τ, ∀ x, |b t x| ≤ B) (u : V) :
    ∃ z : V, ‖z‖ ≤ B*‖u‖ ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, z t x = b t x • u t x := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨f,hf,he⟩ := exists_jointFibreRepresentative u
  let g (z : ℝ × ℝ) := b z.1 z.2 • f z
  have hg : StronglyMeasurable g := hm.stronglyMeasurable.smul hf
  have hL : MemLp g 2 (τ.prod μ) := by
    refine ((memLp_joint_of_square u hf he).norm.const_mul B).mono' hg.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with z hz
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hz z.2) (norm_nonneg _)
  obtain ⟨z,_,hz⟩ := exists_bochnerSquareSections g hg hL
  have hrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, z t x = b t x • u t x := by
    filter_upwards [he,hz] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx'.symm.trans (congrArg (b t x • ·) hx)
  refine ⟨z,Lp.norm_le_mul_norm_of_ae_le_mul ?_,hrep⟩
  filter_upwards [hrep,hb] with t ht hbt
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbt x) (norm_nonneg _)

/-- The order-k Leibniz sum with bounded measurable coefficients has the binomial
budget in the nested square norm and agrees with the pointwise formula. -/
theorem exists_measurablePriceJetProduct_bochnerSquare
    (b : ℕ → ℝ → ℝ → ℝ) (v : ℕ → V) {n : ℕ} {B C : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i ≤ n, Measurable (fun z : ℝ × ℝ => b i z.1 z.2))
    (hb : ∀ᵐ t ∂τ, ∀ i ≤ n, ∀ x, |b i t x| ≤ B)
    (hv : ∀ i ≤ n, ‖v i‖ ≤ C) (k : ℕ) (hk : k ≤ n) :
    ∃ z : V, ‖z‖ ≤ (2 : ℝ)^n*(B*C) ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, z t x =
      vectorPriceJetProduct (fun d => b d t) (fun d => v d t) k x := by
  have p (i : ℕ) (hi : i ≤ k) := exists_measurableScalarMul_bochnerSquare
    (b i) (hm i (hi.trans hk)) (hb.mono fun _ ht => ht i (hi.trans hk)) (v (k-i))
  let a (i : ℕ) := if hi : i ≤ k then (p i hi).choose else 0
  have ha (i : ℕ) (hi : i ≤ k) : a i = (p i hi).choose := dite_eq_left hi
  let c (i : ℕ) := (k.choose i : ℝ)
  let r := Finset.range (k+1)
  have he (i : ℕ) (hi : i ∈ r) :
      ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (c i • a i : V) t x = c i • (b i t x • v (k-i) t x) := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ha i hi']
    let u := (p i hi').choose
    filter_upwards [Lp.coeFn_smul (c i) u,(p i hi').choose_spec.2] with t ht he
    change (c i • u : V) t = c i • u t at ht
    rw [ht]
    filter_upwards [Lp.coeFn_smul (c i) (u t),he] with x hx hx'
    exact hx.trans (congrArg (c i • ·) hx')
  refine ⟨∑ i ∈ r, c i • a i,?_,?_⟩
  · have hC := (norm_nonneg _).trans (hv 0 (Nat.zero_le _))
    refine (norm_sum_range_binomial_smul_le k a (B := B*C) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hB hC))
    intro i hi
    rw [ha i hi]
    exact (p i hi).choose_spec.1.trans
      (mul_le_mul_of_nonneg_left (hv _ ((Nat.sub_le _ _).trans hk)) hB)
  · filter_upwards [Lp.coeFn_fun_finsetSum r (fun i => c i • a i),
      (eventually_all_finset r).mpr he] with t ht et
    have hs : (∑ i ∈ r, c i • a i : V) t = ∑ i ∈ r, (c i • a i : V) t := ht
    rw [hs]
    filter_upwards [Lp.coeFn_fun_finsetSum r (fun i => (c i • a i : V) t),
      (eventually_all_finset r).mpr et] with x hx ex
    exact hx.trans (Finset.sum_congr rfl fun i hi => ex i hi)

end DufetelleMath.Analysis
