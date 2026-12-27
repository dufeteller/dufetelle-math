/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.UniformMoments

/-! Inverse moments of the cutoff CIR factor at positive times. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem cirC_lower_on_horizon (P : CIRParameters) (T t : ℝ)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    (P.xi^2 * Real.exp (-P.kappa*T)/2)*t ≤ cirC P.kappa P.xi t := by
  let k := P.kappa
  have hk := P.kappa_pos
  have hkt := mul_nonneg hk.le ht
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*t)) (Real.exp_pos (-(k*t))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hbase := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left htT hk.le))
  have h₁ := mul_le_mul_of_nonneg_left hbase hkt
  have h₂ : k*t*Real.exp (-(k*T)) ≤ 1-Real.exp (-(k*t)) := by
    nlinarith only [h, h₁]
  unfold cirC
  apply (le_div_iff₀ (by positivity : 0 < 2*P.kappa)).2
  have hs := mul_le_mul_of_nonneg_left h₂ (sq_nonneg P.xi)
  simp only [neg_mul] at hs ⊢
  change _ ≤ P.xi^2 * (1-Real.exp (-(k*t)))
  calc
    _ = P.xi^2 * (k*t*Real.exp (-(k*T))) := by ring
    _ ≤ _ := hs

private theorem laplaceKernel_shift (c d ν s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    laplaceKernel c d ν s ≤ Real.exp 1 * laplaceKernel c (d+c) ν s := by
  have hcs : 0 < 1+c*s := by positivity
  have h : c*s/(1+c*s) ≤ 1 :=
    (div_le_iff₀ hcs).2 (by linarith)
  have he : -(d*s/(1+c*s)) ≤ 1-((d+c)*s/(1+c*s)) := by
    rw [add_mul,add_div]
    linarith
  unfold laplaceKernel
  rw [mul_left_comm (Real.exp 1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [he]))
    (Real.rpow_nonneg hcs.le _)

/-- The affine kernel yields an initial-state envelope at every positive
time. The factor may have an arbitrary positive initial law. -/
theorem cir_inverse_moment_smoothing
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)))
    (p : ℝ) (hp : 0 < p) (hpν : p < P.nu) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ A.T →
      (∫ z, Real.exp (-p*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤
        B * (∫ z, (t+Real.exp z.2)^(-p) ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ))) := by
  intro G
  let m := min (Real.exp (-P.kappa*A.T)) (P.xi^2*Real.exp (-P.kappa*A.T)/2)
  have hκ := P.kappa_pos
  have hξ := P.xi_pos
  have hm : 0 < m := lt_min (Real.exp_pos _) (by positivity)
  let K := Real.Gamma p+p^p*Real.exp (-p)/(P.nu-p)
  have hΓ := Real.Gamma_pos_of_pos hp
  have hK : 0 ≤ K := by
    have hg := sub_pos.mpr hpν
    dsimp [K]
    positivity
  refine ⟨K * Real.exp 1 * (2/m)^p / Real.Gamma p, by positivity, ?_⟩
  intro n t ht htT
  let ν₀ : Measure (ℝ×ℝ) := clippedInitialLaw μ n
  let νt : Measure (ℝ×ℝ) := (G n).curve.law t
  let Y := fun z : ℝ×ℝ => Real.exp z.2
  let c := cirC P.kappa P.xi t
  let d := fun z => Y z*Real.exp (-P.kappa*t)
  let D := fun z => d z+c
  let ν₁ := ENNReal.ofReal (Real.exp 1) • ν₀
  haveI : IsFiniteMeasure ν₁ := ⟨by
    change (ENNReal.ofReal (Real.exp 1) • ν₀) univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν₀ univ)⟩
  have hc : 0 < c := cirC_positive _ _ _ hκ hξ ht
  have hY (z : ℝ×ℝ) : 0 < Y z := Real.exp_pos _
  have hd (z : ℝ×ℝ) : 0 ≤ d z := mul_nonneg (hY z).le (Real.exp_pos _).le
  have hD (z : ℝ×ℝ) : 0 < D z := add_pos_of_nonneg_of_pos (hd z) hc
  have hYm : Measurable Y := measurable_snd.exp
  have hDm : Measurable D := (hYm.mul_const _).add_const _
  have heY (z : ℝ×ℝ) : (1/Y z)^p = Real.exp (-p*z.2) := by
    dsimp [Y]
    rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  obtain ⟨_,_,hi⟩ := fixed_approximation_factor_exponential_moment (G n) hpos (-p)
  have hiY : Integrable (fun z => (1/Y z)^p) νt := by
    simpa only [heY] using (hi t ⟨ht.le,htT⟩).1
  have hDi : Integrable (fun z => (2/D z)^p) ν₁ := by
    apply (integrable_const ((2/c)^p)).mono'
      ((measurable_const.div hDm).pow_const _).aestronglyMeasurable
    apply ae_of_all
    intro z
    have hposz : 0 ≤ 2/D z := div_nonneg (by norm_num) (hD z).le
    change ‖(2 / D z)^p‖ ≤ (2/c)^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hposz _)]
    exact Real.rpow_le_rpow hposz
      (div_le_div_of_nonneg_left (by norm_num) hc (le_add_of_nonneg_left (hd z))) hp.le
  have hiK (E : (ℝ×ℝ)→ℝ) (hmE : Measurable E)
      (h0 : ∀ z, 0 ≤ E z) (s : ℝ) (hs : 0 < s) :
      Integrable (fun z => laplaceKernel c (E z) P.nu s) ν₀ := by
    have hm : Measurable (fun z => laplaceKernel c (E z) P.nu s) := by
      unfold laplaceKernel
      exact measurable_const.mul ((((hmE.mul_const s).div_const _).neg).exp)
    have hbase : 1 ≤ 1+c*s := by linarith [mul_nonneg hc.le hs.le]
    have hpow : (1+c*s)^(-P.nu) ≤ 1 := by
      have hh := P.one_lt_nu
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_of_nonpos zero_lt_one hbase (by linarith : -P.nu ≤ 0))
    have hden : 0 < 1+c*s := zero_lt_one.trans_le hbase
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_of_nonneg (laplace_kernel_nonnegative c (E z) P.nu s hc hs)]
    unfold laplaceKernel
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (h0 z) hs.le) hden.le))
    calc
      _ ≤ 1*Real.exp (-(E z*s/(1+c*s))) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ 1 := by rw [one_mul]; exact he
  have hcomp (s : ℝ) (hs : 0 < s) :
      (∫ z, Real.exp (-(Y z*s)) ∂νt) ≤ ∫ z, laplaceKernel c (D z) P.nu s ∂ν₁ := by
    have h := cir_laplace_evolution (G n) t s ⟨ht.le,htT⟩ hs.le
    have hL : (fun z => Real.exp (-s * Real.exp z.2)) = (fun z => Real.exp (-(Y z*s))) := by
      funext z
      dsimp [Y]
      congr 1
      ring
    have hR : (∫ z, cirPhi P.kappa P.xi P.nu s t (Real.exp z.2) ∂ν₀) =
        ∫ z, laplaceKernel c (d z) P.nu s ∂ν₀ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z =>
        cirPhi_kernel P.kappa P.xi P.nu s t (Y z) hκ hs.le ht.le)
    have hh : (∫ z, Real.exp (-(Y z*s)) ∂νt) ≤ ∫ z, laplaceKernel c (d z) P.nu s ∂ν₀ := by
      rw [←hL, ←hR]
      exact h
    rw [← hR] at hh
    refine hh.trans ?_
    rw [hR]
    change _ ≤ ∫ z, laplaceKernel c (D z) P.nu s ∂(ENNReal.ofReal (Real.exp 1) • ν₀)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← integral_const_mul]
    exact integral_mono (hiK d (hYm.mul_const _) hd s hs)
      ((hiK D hDm (fun z => (hD z).le) s hs).const_mul _) (fun z => laplaceKernel_shift c (d z) P.nu s hc hs)
  have hB := inverse_moment_from_laplace ν₁ νt Y D c P.nu p hc hp hpν hY hD hYm hDm hiY hDi hcomp
  have hin (z : ℝ×ℝ) : m*(t+Y z) ≤ D z := by
    have hm₁ : m ≤ P.xi^2 * Real.exp (-P.kappa*A.T)/2 := min_le_right _ _
    have h₁ := mul_le_mul_of_nonneg_right hm₁ ht.le
    have h₂ := cirC_lower_on_horizon P A.T t ht.le htT
    have h₃ : Real.exp (-P.kappa*A.T) ≤ Real.exp (-P.kappa*t) := by
      simpa only [neg_mul] using Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left htT hκ.le))
    have hm₂ : m ≤ Real.exp (-P.kappa*A.T) := min_le_left _ _
    have h₄ := mul_le_mul_of_nonneg_left (hm₂.trans h₃) (hY z).le
    dsimp [D,d,c]
    rw [mul_add,mul_comm m (Y z)]
    linarith only [h₁,h₂,h₄]
  have hpower (z : ℝ×ℝ) : (2/D z)^p ≤ (2/m)^p*(t+Y z)^(-p) := by
    refine (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hm (add_pos ht (hY z))) (hin z)) hp.le).trans_eq ?_
    rw [show 2/(m*(t+Y z)) = (2/m)*(t+Y z)⁻¹ by rw [div_mul_eq_div_div,div_eq_mul_inv],
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity)]
  have hsum : Integrable (fun z => (t+Y z)^(-p)) ν₀ := by
    apply (integrable_const (t^(-p))).mono'
      ((measurable_const.add hYm).pow_const _).aestronglyMeasurable
    apply ae_of_all
    intro z
    change ‖(t+Y z)^(-p)‖ ≤ t^(-p)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_pos ht (hY z)).le _)]
    exact Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_right (hY z).le) (by linarith)
  have hDi₀ : Integrable (fun z => (2/D z)^p) ν₀ :=
    ((hsum.const_mul ((2/m)^p))).mono'
      ((measurable_const.div hDm).pow_const _).aestronglyMeasurable
      (ae_of_all _ (fun z => (Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by norm_num) (hD z).le) _)).trans_le (hpower z)))
  have hbound := integral_mono hDi₀ (hsum.const_mul ((2/m)^p)) hpower
  rw [integral_const_mul] at hbound
  simp_rw [heY] at hB
  change Real.Gamma p*(∫ z, Real.exp (-p*z.2) ∂νt) ≤
    K*(∫ z, (2/D z)^p ∂(ENNReal.ofReal (Real.exp 1) • ν₀)) at hB
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at hB
  have hfinal := hB.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le) hK)
  have hrw : K*(Real.exp 1*((2/m)^p*(∫ z, (t+Y z)^(-p) ∂ν₀))) =
      ((K*Real.exp 1*(2/m)^p/Real.Gamma p)*(∫ z, (t+Y z)^(-p) ∂ν₀))*Real.Gamma p := by
    field_simp [hΓ.ne']
  rw [hrw, mul_comm (Real.Gamma p)] at hfinal
  exact le_of_mul_le_mul_right hfinal hΓ

/-- All inverse orders below the Feller index are uniformly bounded on
every interval separated from zero. -/
theorem cir_inverse_moment_uniform_after
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ×ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ×ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ×ℝ => Real.exp z.1) (μ : Measure (ℝ×ℝ)))
    (p : ℝ) (hp : 0 < p) (hpν : p < P.nu) (δ : ℝ) (hδ : 0 < δ) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ), δ ≤ t → t ≤ A.T →
      Integrable (fun z : ℝ×ℝ => Real.exp (-p*z.2)) ((G n).curve.law t : Measure (ℝ×ℝ)) ∧
      (∫ z, Real.exp (-p*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤ B := by
  intro G
  obtain ⟨C,hC,h⟩ := cir_inverse_moment_smoothing A P μ hpos hprice p hp hpν
  refine ⟨C*δ^(-p), mul_nonneg hC (Real.rpow_nonneg hδ.le _), ?_⟩
  intro n t hdt htT
  have ht := hδ.trans_le hdt
  obtain ⟨_,_,hi⟩ := fixed_approximation_factor_exponential_moment (G n) hpos (-p)
  refine ⟨(hi t ⟨ht.le,htT⟩).1,(h n t ht htT).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  calc
    _ ≤ ∫ _ : ℝ×ℝ, δ^(-p) ∂(clippedInitialLaw μ n : Measure (ℝ×ℝ)) := by
      apply integral_mono_of_nonneg (f := fun z : ℝ × ℝ => (t+Real.exp z.2)^(-p))
        (ae_of_all _ (fun z => Real.rpow_nonneg (add_pos ht (Real.exp_pos z.2)).le _))
        (integrable_const _)
      exact ae_of_all _ (fun z => Real.rpow_le_rpow_of_nonpos hδ
        (hdt.trans (le_add_of_nonneg_right (Real.exp_pos z.2).le)) (by linarith))
    _ = _ := by simp

end
end LSV.Heston
