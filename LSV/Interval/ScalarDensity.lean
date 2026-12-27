/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.GaussianSignedKernelConvolution
import LSV.GaussianInitialMixture

/-!
# Continuous scalar density at each maturity

A continuous transition kernel gives a single continuous representative
after averaging over the initial price law. The bound is uniform over
arbitrary initial laws, including atoms. The time zero law is separate.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

structure PriceDensity (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) where
  q : ℝ × ℝ → ℝ
  measurable : Measurable q
  law : ∀ t ∈ Ioc 0 T,
    volume.withDensity (fun x => ENNReal.ofReal (q (t,x))) = (Q t : Measure ℝ)
  integrable : ∀ t ∈ Ioc 0 T, Integrable (fun x => q (t,x))
  mass : ∀ t ∈ Ioc 0 T, (∫ x, q (t,x)) = 1
  positive : ∀ t ∈ Ioc 0 T, ∀ x, 0 < q (t,x)
  continuous : ∀ t ∈ Ioc 0 T, Continuous (fun x => q (t,x))
  bound : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 T, ∀ x, q (t,x) ≤ C / sqrt t

theorem kernel_mixture_regular (K : SignedParabolicKernel)
    {T V B : ℝ} (hV : 0 < V) (hB : 0 ≤ B)
    (hk : HasGaussianKernelBound K T V 1 B)
    (hc : ∀ t ∈ Ioc 0 T, Continuous (fun z : ℝ × ℝ => K ((0,t),z)))
    (μ : ProbabilityMeasure ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 T,
      Continuous (fun y => ∫ x, K ((0,t),(x,y)) ∂(μ : Measure ℝ)) ∧
      ∀ y, (∫ x, K ((0,t),(x,y)) ∂(μ : Measure ℝ)) ≤ C / sqrt t := by
  let C := B * (sqrt (2 * π * V))⁻¹ + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' := ht.1
  have hb (x y : ℝ) : ‖K ((0,t),(x,y))‖ ≤ C / sqrt t := by
    have h := hk 0 t le_rfl ht.1 ht.2 x y
    simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul,sub_zero] at h
    rw [Real.norm_eq_abs]
    refine (h.trans (mul_le_mul_of_nonneg_left
      (gaussianHeatKernel_le_center _ _ (mul_pos hV ht.1)) hB)).trans ?_
    have he : gaussianHeatKernel (V*t) 0 = (sqrt (2 * π * V))⁻¹ / sqrt t := by
      simp only [gaussianHeatKernel,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
        exp_zero,mul_one,← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2 * π * V)]
      rw [mul_inv,div_eq_mul_inv]
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)
  constructor
  · apply continuous_of_dominated (bound := fun _ => C / sqrt t)
    · exact fun y => ((hc _ ht).comp
        (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
    · exact fun y => ae_of_all _ fun x => hb x y
    · exact integrable_const _
    · exact ae_of_all _ fun x => (hc _ ht).comp (continuous_const.prodMk continuous_id)
  · intro y
    have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ))
      (ae_of_all _ fun x => hb x y)
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h

end
end LSV.Interval
