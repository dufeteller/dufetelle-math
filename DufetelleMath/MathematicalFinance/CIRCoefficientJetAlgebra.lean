/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetPair
import Foundations.Analysis.WeakScalarPriceJetLeibniz
import Foundations.Analysis.BinomialPriceProductBudget

/-! Classical coefficient jets for normalized prices and covariance fluxes. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {τ : Measure ℝ} {n : ℕ} {u v : ℕ → ℝ → ℝ → ℝ} {B C : ℝ}

/-- The price jet of a constant field. -/
noncomputable def cirConstantCoefficientJet (a : ℝ) (k : ℕ) (_t _x : ℝ) :=
  if k = 0 then a else 0

/-- Leibniz coordinates for the product of two model coefficients. -/
noncomputable def cirCoefficientJetProduct (u v : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  scalarPriceJetProduct (fun d => u d t) (fun d => v d t) k

theorem cirCoefficientJetProduct_zero (t x : ℝ) :
    cirCoefficientJetProduct u v 0 t x = u 0 t x * v 0 t x := by
  simp [cirCoefficientJetProduct,scalarPriceJetProduct]

theorem isCIRBoundedPriceJet_const (τ : Measure ℝ) (n : ℕ) (a : ℝ) :
    IsCIRBoundedPriceJet τ (cirConstantCoefficientJet a) n |a| := by
  refine ⟨abs_nonneg _,fun _ _ => measurable_const,ae_of_all _ ?_,ae_of_all _ ?_⟩
  · intro t d _ x
    by_cases h : d = 0
    · simp [cirConstantCoefficientJet,h]
    · simp [cirConstantCoefficientJet,h]
  · intro t d _ x
    exact hasDerivAt_const _ _

theorem IsCIRBoundedPriceJet.add (h : IsCIRBoundedPriceJet τ u n B) (g : IsCIRBoundedPriceJet τ v n C) :
    IsCIRBoundedPriceJet τ (fun d t x => u d t x + v d t x) n (B+C) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,fun d hd => (h.measurable d hd).add (g.measurable d hd),?_,?_⟩
  · filter_upwards [h.bound,g.bound] with t ht et
    exact fun d hd x => (abs_add_le _ _).trans (add_le_add (ht d hd x) (et d hd x))
  · filter_upwards [h.deriv,g.deriv] with t ht et
    exact fun d hd x => (ht d hd x).add (et d hd x)

theorem IsCIRBoundedPriceJet.const_mul (h : IsCIRBoundedPriceJet τ u n B) (a : ℝ) :
    IsCIRBoundedPriceJet τ (fun d t x => a * u d t x) n (|a| * B) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun d hd => measurable_const.mul (h.measurable d hd),?_,?_⟩
  · filter_upwards [h.bound] with t ht
    exact fun d hd x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (ht d hd x) (abs_nonneg a))
  · filter_upwards [h.deriv] with t ht
    exact fun d hd x => (ht d hd x).const_mul a

private theorem coeffProduct_hasDerivAt {k : ℕ} (hk : k < n) (t x : ℝ)
    (hu : ∀ d < n, ∀ y, HasDerivAt (u d t) (u (d+1) t y) y)
    (hv : ∀ d < n, ∀ y, HasDerivAt (v d t) (v (d+1) t y) y) :
    HasDerivAt (cirCoefficientJetProduct u v k t) (cirCoefficientJetProduct u v (k+1) t x) x := by
  have he : cirCoefficientJetProduct u v k t =
      ∑ i ∈ Finset.range (k+1), (fun y => (k.choose i : ℝ)*(u i t y*v (k-i) t y)) := by
    funext y
    simp only [cirCoefficientJetProduct,scalarPriceJetProduct,Finset.sum_apply]
  have h := HasDerivAt.sum (u := Finset.range (k+1)) fun i hi =>
    ((hu i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans_lt hk) x).mul
      (hv (k-i) ((Nat.sub_le _ _).trans_lt hk) x)).const_mul (k.choose i : ℝ)
  rw [he]
  convert h using 1
  unfold cirCoefficientJetProduct scalarPriceJetProduct
  rw [Finset.sum_choose_succ_mul (fun i l => u i t x*v l t x) k,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show k+1-i = k-i+1 by omega]
  ring

/-- Uniform product cost for the classical coefficient jets, valid at every horizon. -/
theorem IsCIRBoundedPriceJet.mul (h : IsCIRBoundedPriceJet τ u n B) (g : IsCIRBoundedPriceJet τ v n C) :
    IsCIRBoundedPriceJet τ (cirCoefficientJetProduct u v) n ((2 : ℝ)^n*(B*C)) := by
  have hp := mul_nonneg h.nonneg g.nonneg
  refine ⟨mul_nonneg (by positivity) hp,?_,?_,?_⟩
  · intro d hd
    exact Finset.measurable_fun_sum _ fun i hi => measurable_const.mul
      ((h.measurable i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd)).mul
        (g.measurable (d-i) ((Nat.sub_le _ _).trans hd)))
  · filter_upwards [h.bound,g.bound] with t ht et
    intro d hd x
    have H := norm_sum_range_binomial_smul_le d (fun i => u i t x * v (d-i) t x)
      (B := B*C) (fun i hi => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (ht i (hi.trans hd) x) (et (d-i) ((Nat.sub_le _ _).trans hd) x)
          (abs_nonneg _) h.nonneg)
    exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hp)
  · filter_upwards [h.deriv,g.deriv] with t ht et
    exact fun d hd x => coeffProduct_hasDerivAt hd t x ht et

end DufetelleMath.MathematicalFinance
