/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.InverseMomentSmoothing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Time integration of the CIR initial-state inverse-moment envelope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem integral_shift_inverse_bound (p y T : ℝ)
    (hp : 1 < p) (hy : 0 < y) (hT : 0 ≤ T) :
    (∫ t, (t+y)^(-p) ∂(compactTimeMeasure T)) ≤ y^(1-p)/(p-1) := by
  change (∫ t in Icc (0:ℝ) T, (t+y)^(-p)) ≤ _
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x^(-p)) y,
    zero_add, intervalIntegral.integral_of_le (by linarith : y ≤ T+y)]
  have he : -p < -1 := by linarith
  calc
    _ ≤ ∫ x in Ioi y, x^(-p) := by
      apply setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt he hy)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (hy.trans hx).le _
      · exact ae_of_all _ (fun x hx => hx.1)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he hy, show -p+1 = 1-p by ring]
      rw [show 1-p = -(p-1) by ring, div_neg, neg_div, neg_neg]

/-- Integrating in time reduces the required inverse order by one. The bound
holds on the actual cutoff occupation measures with a constant uniform in
the cutoff index. -/
theorem cir_inverse_moment_occupation
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)))
    (p : ℝ) (hp : 1 < p) (hpν : p < P.nu) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      (∫ w : ℝ × (ℝ × ℝ), Real.exp (-p*w.2.2) ∂Ω) ≤
        B * (∫ z, Real.exp (-(p-1)*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ))) := by
  intro G
  let m := compactTimeMeasure A.T
  obtain ⟨B,hB,hest⟩ := cir_inverse_moment_smoothing A P μ hpos hprice p (by linarith) hpν
  refine ⟨B/(p-1), div_nonneg hB (by linarith), ?_⟩
  intro n Q Ω
  let ν₀ : Measure (ℝ×ℝ) := clippedInitialLaw μ n
  let F := fun w : ℝ × (ℝ × ℝ) => (w.1+Real.exp w.2.2)^(-p)
  have he := epsilon_pos n
  have ht : ∀ᵐ t ∂m, t ∈ Ioc 0 A.T := by
    change ∀ᵐ t ∂volume.restrict (Icc 0 A.T), t ∈ Ioc 0 A.T
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have hF : Integrable F (m.prod ν₀) := by
    have hm : Measurable (fun w : ℝ × (ℝ × ℝ) => w.1+Real.exp w.2.2) := by fun_prop
    apply (integrable_const ((epsilon n)^(-p))).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae (clippedInitial_factor_ge_epsilon μ n)] with w hw hz
    have hh : epsilon n ≤ w.1+Real.exp w.2.2 :=
      hz.trans (le_add_of_nonneg_left hw.1.le)
    change ‖(w.1+Real.exp w.2.2)^(-p)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (he.le.trans hh) _)]
    exact Real.rpow_le_rpow_of_nonpos he hh (by linarith)
  have hExp := fixed_approximation_factor_exponential_occupation (G n) hpos (-p)
  have hi := (Measure.integrable_compProd_iff (by fun_prop :
      AEStronglyMeasurable (fun w : ℝ × (ℝ × ℝ) => Real.exp (-p*w.2.2)) Ω)).mp hExp
  have hI : Integrable (fun t => ∫ z, Real.exp (-p*z.2) ∂(Q.law t : Measure (ℝ×ℝ))) m := by
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at hi
    exact hi.2
  have hE (z : ℝ×ℝ) : (Real.exp z.2)^(1-p) = Real.exp (-(p-1)*z.2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hR : Integrable (fun z : ℝ×ℝ => Real.exp (-(p-1)*z.2)) ν₀ := by
    have hh := (initial_log_approximation μ hpos).gaussian n 1 zero_le_one
    rw [(initial_log_approximation μ hpos).actual n] at hh
    apply (hh.const_mul (Real.exp ((p-1)^2/4))).mono' (by fun_prop)
    exact ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [Pi.mul_apply, one_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (z.2+(p-1)/2)])
  change (∫ w : ℝ × (ℝ × ℝ), Real.exp (-p*w.2.2) ∂Ω) ≤ _
  rw [Measure.integral_compProd hExp]
  calc
    _ ≤ ∫ t, B * (∫ z, F (t,z) ∂ν₀) ∂m := by
      apply integral_mono_ae hI (hF.integral_prod_left.const_mul B)
      filter_upwards [ht] with t ht
      exact hest n t ht.1 ht.2
    _ = B * (∫ z, ∫ t, F (t,z) ∂m ∂ν₀) := by
      rw [integral_const_mul, integral_integral_swap hF]
    _ ≤ B * (∫ z, Real.exp (-(p-1)*z.2)/(p-1) ∂ν₀) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact integral_mono hF.integral_prod_right (hR.div_const _) (fun z => by
        simpa only [F,hE] using integral_shift_inverse_bound p (Real.exp z.2) A.T hp
          (Real.exp_pos _) A.T_pos.le)
    _ = _ := by
      rw [integral_div]
      change B * ((∫ z, Real.exp (-(p-1)*z.2) ∂ν₀)/(p-1)) =
        B/(p-1) * (∫ z, Real.exp (-(p-1)*z.2) ∂ν₀)
      ring

/-- A single initial inverse moment of order `p-1` controls the entire
occupation budget of order `p`. -/
theorem cir_uniform_inverse_occupation_of_initial_moment
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)))
    (p : ℝ) (hp : 1 < p) (hpν : p < P.nu)
    (hi : Integrable (fun z : ℝ×ℝ => z.2^(-(p-1))) (μ : Measure (ℝ×ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (-p*w.2.2)) Ω ∧
        (∫ w : ℝ × (ℝ × ℝ), Real.exp (-p*w.2.2) ∂Ω) ≤ B := by
  intro G
  obtain ⟨C,hC,hb⟩ := cir_inverse_moment_occupation A P μ hpos hprice p hp hpν
  let I := initial_log_approximation μ hpos
  let K := 1+∫ z, z.2^(-(p-1)) ∂(μ : Measure (ℝ×ℝ))
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  refine ⟨C*K,mul_nonneg hC hK,fun n => ⟨?_,?_⟩⟩
  · exact fixed_approximation_factor_exponential_occupation (G n) hpos (-p)
  · have hh := (I.moments (-(p-1)) hi n).2
    rw [I.actual n] at hh
    exact (hb n).trans (mul_le_mul_of_nonneg_left hh hC)

end
end LSV.Heston
