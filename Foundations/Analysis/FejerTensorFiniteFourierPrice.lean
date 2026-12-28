/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FejerTensorPointwisePayoff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Finite two-fixing characteristic expectations of the product Fejér means. -/

open AddCircle Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.Analysis

variable {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]

local notation "P" => AddCircle T × AddCircle S
local notation "λp" => Measure.prod (haarAddCircle (T := T)) (haarAddCircle (T := S))

/-- The product character on the two fixing coordinates. -/
noncomputable def addCircleTensorFourier (n : ℤ × ℤ) (x : P) : ℂ :=
  fourier n.1 x.1*fourier n.2 x.2

/-- The two-fixing Fourier coefficient relative to normalized product Haar. -/
noncomputable def addCircleTensorFourierCoeff (f : P → ℂ) (n : ℤ × ℤ) : ℂ :=
  ∫ u, addCircleTensorFourier (-n.1,-n.2) u*f u ∂λp

omit [Fact (0 < T)] [Fact (0 < S)] in
/-- The two fixing frequencies give a continuous character of modulus one. -/
theorem continuous_addCircleTensorFourier (n : ℤ × ℤ) : Continuous (addCircleTensorFourier (T := T) (S := S) n) :=
  ((fourier n.1).continuous.comp continuous_fst).mul ((fourier n.2).continuous.comp continuous_snd)

omit [Fact (0 < T)] [Fact (0 < S)] in
private theorem norm_addCircleTensorFourier (n : ℤ × ℤ) (u : P) : ‖addCircleTensorFourier n u‖ = 1 := by
  rw [addCircleTensorFourier,norm_mul,show ‖fourier n.1 u.1‖ = 1 from Circle.norm_coe _,
    show ‖fourier n.2 u.2‖ = 1 from Circle.norm_coe _,one_mul]

omit [Fact (0 < T)] [Fact (0 < S)] in
private theorem addCircleTensorFourier_sub (n : ℤ × ℤ) (x y : P) :
    addCircleTensorFourier n (x-y) = addCircleTensorFourier n x*addCircleTensorFourier (-n.1,-n.2) y := by
  have h {U : ℝ} (n : ℤ) (x y : AddCircle U) : fourier n (x-y) = fourier n x*fourier (-n) y := by
    rw [fourier_apply,zsmul_sub,sub_eq_add_neg,toCircle_add,Circle.coe_mul,
      ← neg_smul,← fourier_apply,← fourier_apply]
  simp only [addCircleTensorFourier,Prod.fst_sub,Prod.snd_sub,h]
  ring

private theorem integral_tensorFourier_shifted_payoff (n : ℤ × ℤ) (x : P) (f : P → ℂ) :
    (∫ u, addCircleTensorFourier n u*f (x-u) ∂λp) =
      addCircleTensorFourier n x*addCircleTensorFourierCoeff f n := by
  let : λp.IsNegInvariant := ⟨by
    change Measure.map (Prod.map (fun v : AddCircle T => -v) (fun v : AddCircle S => -v)) λp = λp
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,Measure.map_neg_eq_self,Measure.map_neg_eq_self]⟩
  let g (v : P) := addCircleTensorFourier n (x-v)*f v
  have h : (∫ u, g (x-u) ∂λp) = ∫ u, g u ∂λp := integral_sub_left_eq_self g λp x
  have hShift (u : P) : g (x-u) = addCircleTensorFourier n u*f (x-u) := by
    dsimp only [g]
    rw [sub_sub_cancel]
  calc
    _ = ∫ u, g (x-u) ∂λp := integral_congr_ae (ae_of_all _ fun u => (hShift u).symm)
    _ = ∫ u, g u ∂λp := h
    _ = ∫ u, addCircleTensorFourier n x*(addCircleTensorFourier (-n.1,-n.2) u*f u) ∂λp := by
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [g]
      rw [addCircleTensorFourier_sub,mul_assoc]
    _ = _ := integral_const_mul _ _

private def spectrumPairs (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range N ×ˢ Finset.range N)

private def spectrumFrequency (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ × ℤ :=
  ((p.1.1 : ℤ)-(p.1.2 : ℤ),(p.2.1 : ℤ)-(p.2.2 : ℤ))

omit [Fact (0 < T)] [Fact (0 < S)] in
private theorem ofReal_addCircleTensorFejerKernel_eq_pair_sum (N : ℕ) (u : P) :
    (addCircleTensorFejerKernel N u : ℂ) =
      (∑ p ∈ spectrumPairs N, addCircleTensorFourier (spectrumFrequency p) u)/(N : ℂ)^2 := by
  rw [addCircleTensorFejerKernel,Complex.ofReal_mul,ofReal_addCircleFejerKernel_eq_pair_sum,
    ofReal_addCircleFejerKernel_eq_pair_sum,div_mul_div_comm,← pow_two]
  congr 1
  simp only [spectrumPairs,Finset.sum_product,spectrumFrequency,addCircleTensorFourier]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  simp_rw [Finset.mul_sum]

/-- For two fixing coordinates the Fejér convolution is a finite sum of
product characters, with the four nonnegative indices displayed explicitly. -/
theorem addCircleTensorFejerMean_eq_fourier_pair_sum (N : ℕ) {f : P → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (x : P) :
    addCircleTensorFejerMean N f x =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        addCircleTensorFourierCoeff f ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ))*
        addCircleTensorFourier ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ)) x)/(N : ℂ)^2 := by
  let G (p : (ℕ × ℕ) × (ℕ × ℕ)) (u : P) := addCircleTensorFourier (spectrumFrequency p) u*f (x-u)
  have hGi (p : (ℕ × ℕ) × (ℕ × ℕ)) : Integrable (G p) λp := by
    refine (integrable_const B).mono'
      (((continuous_addCircleTensorFourier _).measurable).mul (hf.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    dsimp only [G]
    rw [norm_mul,norm_addCircleTensorFourier,one_mul]
    exact hB _
  have hExp (u : P) :
      addCircleTensorFejerKernel N u • f (x-u) = (∑ p ∈ spectrumPairs N, G p u)/(N : ℂ)^2 := by
    change (addCircleTensorFejerKernel N u : ℂ)*f (x-u) = _
    rw [ofReal_addCircleTensorFejerKernel_eq_pair_sum,div_mul_eq_mul_div,Finset.sum_mul]
  calc
    _ = ∫ u, (∑ p ∈ spectrumPairs N, G p u)/(N : ℂ)^2 ∂λp := integral_congr_ae (ae_of_all _ hExp)
    _ = (∑ p ∈ spectrumPairs N, ∫ u, G p u ∂λp)/(N : ℂ)^2 := by
      rw [integral_div,integral_finsetSum _ (fun p _ => hGi p)]
    _ = (∑ p ∈ spectrumPairs N, addCircleTensorFourierCoeff f (spectrumFrequency p)*
        addCircleTensorFourier (spectrumFrequency p) x)/(N : ℂ)^2 := by
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (integral_tensorFourier_shifted_payoff _ x f).trans (mul_comm _ _)
    _ = _ := by simp only [spectrumPairs,Finset.sum_product,spectrumFrequency]

/-- The expected tensor Fejér payoff is computed from finitely many joint
characteristic expectations of the pricing measure. -/
theorem integral_addCircleTensorFejerMean_eq_characteristic (μ : Measure P) [IsFiniteMeasure μ]
    (N : ℕ) {f : P → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    (∫ u, addCircleTensorFejerMean N f u ∂μ) =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        addCircleTensorFourierCoeff f ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ))*
        (∫ u, addCircleTensorFourier ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ)) u ∂μ))/(N : ℂ)^2 := by
  have hI (n : ℤ × ℤ) : Integrable (fun u : P => addCircleTensorFourierCoeff f n*addCircleTensorFourier n u) μ :=
    ((continuous_addCircleTensorFourier n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [addCircleTensorFejerMean_eq_fourier_pair_sum N hf hB]
  rw [integral_div,integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI _)]
  simp_rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI _),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI _),
    integral_finsetSum _ (fun j _ => hI _),integral_const_mul]

end DufetelleMath.Analysis
