/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.Generator
import LSV.Heston.CIR.MomentEvolution
import LSV.Heston.CIR.UniformMoments
import LSV.Heston.CIR.GeneratorAlgebra

/-! Time-integrated inverse-square defect of the selected CIR laws. -/

set_option autoImplicit false
namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem inverseLog_substitutions (z α : ℝ) :
    Real.exp (-1 * z) = 1 / Real.exp z ∧
    Real.exp (-2 * z) = 1 / (Real.exp z) ^ (2 : ℕ) ∧
    Real.exp (-(1 + α) * z) = (Real.exp z)⁻¹ ^ α / Real.exp z := by
  refine ⟨by rw [neg_one_mul, Real.exp_neg, one_div], ?_, ?_⟩
  · rw [show -2 * z = -(z + z) by ring, Real.exp_neg, Real.exp_add, pow_two, one_div]
  · have h : (Real.exp z)⁻¹ ^ α = Real.exp (-(α * z)) := by
      rw [← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    rw [h, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring

private theorem inverseDefect_log_generator (κ θ ξ ε z : ℝ) (he : 0 < ε) :
    ε * ((regularizedDrift κ θ ξ ε (Real.exp z) * (-1) +
        (regularizedEta ξ ε (Real.exp z)) ^ 2 / 2 * (-1) ^ 2) * Real.exp (-1 * z)) =
      -κ * θ * (ε * Real.exp (-2 * z)) + κ * ε * Real.exp (-1 * z) +
        ξ ^ 2 * (ε / (Real.exp z * (Real.exp z + ε))) := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  obtain ⟨h₁,h₂,_⟩ := inverseLog_substitutions z 0
  rw [h₁, h₂, regularized_eta_square ξ ε y he hy]
  change ε * ((regularizedDrift κ θ ξ ε y * (-1) +
        (ξ ^ 2 / (y + ε)) / 2 * (-1) ^ 2) * (1 / y)) =
      -κ * θ * (ε * (1 / y ^ 2)) + κ * ε * (1 / y) + ξ ^ 2 * (ε / (y * (y + ε)))
  unfold regularizedDrift
  field_simp [hy.ne', (add_pos hy he).ne']
  <;> ring

private theorem inverseDefect_fraction (ε z α : ℝ)
    (he : 0 < ε) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ε / (Real.exp z * (Real.exp z + ε)) ≤
      ε ^ α * Real.exp (-(1 + α) * z) := by
  refine (regularization_defect_power_bound ε (Real.exp z) α (Real.exp_pos _) he hα hα1).trans_eq ?_
  rw [Real.div_rpow he.le (Real.exp_pos _).le, (inverseLog_substitutions z α).2.2,
    Real.inv_rpow (Real.exp_pos _).le]
  ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- The factor's strict Feller margin leaves room for an inverse moment
of order strictly above one, even when the inverse second moment diverges. -/
def cirDefectExponent (P : CIRParameters) : ℝ := min 1 (P.nu - 1) / 2

theorem cirDefectExponent_bounds (P : CIRParameters) :
    0 < cirDefectExponent P ∧ cirDefectExponent P ≤ 1 ∧
      1 + cirDefectExponent P < P.nu := by
  have hn := P.one_lt_nu
  have hp := lt_min (show (0 : ℝ) < 1 by norm_num) (sub_pos.mpr hn)
  have h₁ := min_le_left (1 : ℝ) (P.nu - 1)
  have hν := min_le_right (1 : ℝ) (P.nu - 1)
  unfold cirDefectExponent
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem occupation_exponential_integral_bound
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c N : ℝ)
    (hN : ∀ t ∈ Icc 0 A.T, (∫ z, Real.exp (c * z.2) ∂(G.curve.law t : Measure (ℝ × ℝ))) ≤ N) :
    (∫ w : ℝ × (ℝ × ℝ), Real.exp (c * w.2.2) ∂((compactTimeMeasure A.T) ⊗ₘ
      narrowContinuousKernel G.curve.law G.curve.continuous)) ≤ A.T * N := by
  rw [Measure.integral_compProd (fixed_approximation_factor_exponential_occupation G hpos c)]
  have hi := (Measure.integrable_compProd_iff (by fun_prop :
      AEStronglyMeasurable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2))
        ((compactTimeMeasure A.T) ⊗ₘ narrowContinuousKernel G.curve.law G.curve.continuous))).mp
      (fixed_approximation_factor_exponential_occupation G hpos c)
  have hI : Integrable (fun t => ∫ z : ℝ × ℝ, Real.exp (c * z.2)
      ∂(G.curve.law t : Measure (ℝ × ℝ))) (compactTimeMeasure A.T) := by
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hi
    exact hi.2
  calc
    _ ≤ ∫ _ : ℝ, N ∂(compactTimeMeasure A.T) := by
      apply integral_mono_ae hI (integrable_const N)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
        with t ht
      exact hN t ht
    _ = _ := by
      simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, A.T_pos.le]

/-- The compensated inverse-square estimate before any uniform initial
moment bounds are imposed. -/
theorem cir_inverse_square_defect_bound
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (n : ℕ) :
    let G := g0_approximation_family A P μ hpos hprice
    let Q := (G n).curve
    let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
    let α := cirDefectExponent P
    let ε := epsilon n
    P.kappa * P.theta * (∫ w : ℝ × (ℝ × ℝ), ε * Real.exp (-2*w.2.2) ∂Ω) ≤
      ε * (∫ z, Real.exp (-1*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
      P.kappa * ε * (∫ w : ℝ × (ℝ × ℝ), Real.exp (-1*w.2.2) ∂Ω) +
      P.xi^2 * ε^α * (∫ w : ℝ × (ℝ × ℝ), Real.exp (-(1+α)*w.2.2) ∂Ω) := by
  intro G Q Ω α ε
  obtain ⟨hα, hα₁, _⟩ := cirDefectExponent_bounds P
  have he := epsilon_pos n
  have hT := A.T_pos
  let f := fun (c : ℝ) (w : ℝ × (ℝ × ℝ)) => Real.exp (c * w.2.2)
  let d := regularized_coefficients A P n
  let L := fun w : ℝ × (ℝ × ℝ) =>
    (d.b (w.1,w.2.2) * (-1) + d.eta (w.1,w.2.2) ^ 2 / 2 * (-1) ^ 2) * f (-1) w
  let J := ∫ w, ε * f (-2) w ∂Ω
  let M₀ := ∫ z : ℝ × ℝ, Real.exp (-1 * z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))
  let Mₜ := ∫ z : ℝ × ℝ, Real.exp (-1 * z.2) ∂(Q.law A.T : Measure (ℝ × ℝ))
  have hmₜ : 0 ≤ Mₜ := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hi (c : ℝ) : Integrable (f c) Ω :=
    fixed_approximation_factor_exponential_occupation (G n) hpos c
  have hJi : Integrable (fun w => ε * f (-2) w) Ω := (hi (-2)).const_mul ε
  have ht : A.T ∈ Icc 0 A.T := ⟨hT.le,le_rfl⟩
  obtain ⟨hLi, hE⟩ := cir_log_power_evolution (G n) hpos (-1) A.T ht
  change Integrable L (volume.restrict (Ioc 0 A.T) ⊗ₘ
    narrowContinuousKernel Q.law Q.continuous) at hLi
  have hL : Integrable L Ω := by
    rw [restrict_Ioc_eq_restrict_Icc] at hLi
    exact hLi
  have heq : Mₜ = M₀ + ∫ w, L w ∂Ω := by
    rw [intervalIntegral.integral_of_le hT.le] at hE
    change Mₜ = M₀ + ∫ s in Ioc 0 A.T, ∫ z, L (s,z) ∂(narrowContinuousKernel
      Q.law Q.continuous s) at hE
    rw [← Measure.integral_compProd hLi, restrict_Ioc_eq_restrict_Icc] at hE
    exact hE
  let R := fun w => -P.kappa * P.theta * (ε * f (-2) w) +
    P.kappa * ε * f (-1) w + P.xi ^ 2 * ε ^ α * f (-(1 + α)) w
  have hr₀ : Integrable (fun w => -P.kappa * P.theta * (ε * f (-2) w)) Ω :=
    hJi.const_mul _
  have hr₁ : Integrable (fun w => P.kappa * ε * f (-1) w) Ω := (hi (-1)).const_mul _
  have hrα : Integrable (fun w => P.xi ^ 2 * ε ^ α * f (-(1 + α)) w) Ω :=
    (hi (-(1 + α))).const_mul _
  have hLR : (∫ w, ε * L w ∂Ω) ≤ ∫ w, R w ∂Ω := by
    apply integral_mono (hL.const_mul ε) ((hr₀.add hr₁).add hrα)
    intro w
    have hh := inverseDefect_log_generator P.kappa P.theta P.xi ε w.2.2 he
    change ε * L w = _ at hh
    change ε * L w ≤ R w
    rw [hh]
    have hfrac := inverseDefect_fraction ε w.2.2 α he hα.le hα₁
    dsimp [R,f]
    nlinarith only [mul_le_mul_of_nonneg_left hfrac (sq_nonneg P.xi)]
  rw [integral_const_mul, show (∫ w, R w ∂Ω) =
        -P.kappa * P.theta * J + P.kappa * ε * (∫ w, f (-1) w ∂Ω) +
          P.xi ^ 2 * ε ^ α * (∫ w, f (-(1 + α)) w ∂Ω) by
      have hsum := integral_add (hr₀.add hr₁) hrα
      change (∫ w, R w ∂Ω) = (∫ w, -P.kappa * P.theta * (ε * f (-2) w) +
        P.kappa * ε * f (-1) w ∂Ω) + ∫ w, P.xi ^ 2 * ε ^ α * f (-(1 + α)) w ∂Ω at hsum
      rw [hsum, integral_add hr₀ hr₁]
      simp only [J, integral_const_mul]] at hLR
  change P.kappa * P.theta * J ≤ ε * M₀ + P.kappa * ε * _ + P.xi^2 * ε^α * _
  have hLval : (∫ w, L w ∂Ω) = Mₜ - M₀ := by linarith only [heq]
  rw [hLval, mul_sub] at hLR
  linarith only [hLR, mul_nonneg he.le hmₜ]

/-- The defect in inverse order two is small after time integration. The
budget comes from the same clipped approximants and only needs the original
moment hypotheses of the CIR class. -/
theorem cir_integrated_defect
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m > 0, Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := (compactTimeMeasure A.T) ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w : ℝ × (ℝ × ℝ) => epsilon n * Real.exp (-2 * w.2.2)) Ω ∧
      (∫ w : ℝ × (ℝ × ℝ), epsilon n * Real.exp (-2 * w.2.2) ∂Ω) ≤
        B * epsilon n ^ cirDefectExponent P := by
  intro G
  let α := cirDefectExponent P
  obtain ⟨hα, hα₁, hαν⟩ := cirDefectExponent_bounds P
  have hν := P.one_lt_nu
  have hk := P.kappa_pos
  have hθ := P.theta_pos
  have hT := A.T_pos
  have h1α : 0 < 1 + α := by dsimp [α]; linarith
  obtain ⟨N₁, hN₁, b₁⟩ := (cir_uniform_moments A P μ hpos hprice hpositive hinverse).2 1
    zero_lt_one hν
  obtain ⟨Nα, hNα, bα⟩ := (cir_uniform_moments A P μ hpos hprice hpositive hinverse).2 (1 + α)
    h1α hαν
  let N₀ := 1 + ∫ z : ℝ × ℝ, z.2 ^ (-(1 : ℝ)) ∂(μ : Measure (ℝ × ℝ))
  have hN₀ : 0 ≤ N₀ := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  let B := (N₀ + P.kappa * A.T * N₁ + P.xi ^ 2 * A.T * Nα) / (P.kappa * P.theta)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n Q Ω
  let ε := epsilon n
  have he := epsilon_pos n
  have he₁ : ε ≤ 1 := by
    dsimp [ε, epsilon]
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have her : ε ≤ ε ^ α := Real.self_le_rpow_of_le_one he.le he₁ hα₁
  let J := ∫ w : ℝ × (ℝ × ℝ), ε * Real.exp (-2*w.2.2) ∂Ω
  let M₀ := ∫ z : ℝ × ℝ, Real.exp (-1*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))
  have hJi : Integrable (fun w : ℝ × (ℝ × ℝ) => ε * Real.exp (-2*w.2.2)) Ω :=
    (fixed_approximation_factor_exponential_occupation (G n) hpos (-2)).const_mul ε
  have hs₁ := occupation_exponential_integral_bound (G n) hpos (-1) N₁ (fun t ht => (b₁ n t ht).2)
  have hsα := occupation_exponential_integral_bound (G n) hpos (-(1 + α)) Nα
    (fun t ht => (bα n t ht).2)
  let I := initial_log_approximation μ hpos
  have hm₀ := I.moments (-1) (hinverse 1 zero_lt_one hν) n
  rw [I.actual n] at hm₀
  have hM₀ : M₀ ≤ N₀ := hm₀.2
  have hraw := cir_inverse_square_defect_bound A P μ hpos hprice n
  change P.kappa * P.theta * J ≤ ε * M₀ +
      P.kappa * ε * (∫ w : ℝ × (ℝ × ℝ), Real.exp (-1*w.2.2) ∂Ω) +
      P.xi^2 * ε^α * (∫ w : ℝ × (ℝ × ℝ), Real.exp (-(1+α)*w.2.2) ∂Ω) at hraw
  have h₁ := mul_le_mul_of_nonneg_left hs₁ (mul_nonneg hk.le he.le)
  have h₂ := mul_le_mul_of_nonneg_left hsα
    (mul_nonneg (sq_nonneg P.xi) (Real.rpow_nonneg he.le α))
  refine ⟨hJi, ?_⟩
  change J ≤ B * ε^α
  rw [show B * ε^α =
      ((N₀ + P.kappa * A.T * N₁ + P.xi^2 * A.T * Nα) * ε^α) /
        (P.kappa * P.theta) by simp [B, div_mul_eq_mul_div]]
  apply (le_div_iff₀ (mul_pos hk hθ)).2
  nlinarith only [hraw,h₁,h₂,mul_le_mul_of_nonneg_left hM₀ he.le,
    mul_le_mul_of_nonneg_right her hN₀,
    mul_le_mul_of_nonneg_right her (mul_nonneg (mul_nonneg hk.le hT.le) hN₁)]


/-- Sum of the absolute regularisation errors in the log drift and diffusion
variance, evaluated at the same state. -/
def cirLogCoefficientDefect (P : CIRParameters) (n : ℕ) (z : ℝ) : ℝ :=
  let y := Real.exp z
  |regularizedDrift P.kappa P.theta P.xi (epsilon n) y -
    ((P.kappa * P.theta - P.xi ^ 2 / 2) / y - P.kappa)| +
  |regularizedEta P.xi (epsilon n) y ^ 2 - P.xi ^ 2 / y|

private theorem cirLogCoefficientDefect_formula (P : CIRParameters) (n : ℕ) (z : ℝ) :
    cirLogCoefficientDefect P n z =
      (3 * P.xi ^ 2 / 2) * (epsilon n / (Real.exp z * (Real.exp z + epsilon n))) := by
  let y := Real.exp z
  let e := epsilon n
  have hy : 0 < y := Real.exp_pos _
  have he : 0 < e := epsilon_pos n
  have h := variance_defect P.xi e y hy he
  change P.xi ^ 2 / y - P.xi ^ 2 / (y+e) = _ at h
  have h₀ : 0 ≤ P.xi ^ 2 * e / (y * (y+e)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) he.le) (mul_nonneg hy.le (add_nonneg hy.le he.le))
  have hb :
      regularizedDrift P.kappa P.theta P.xi e y -
        ((P.kappa * P.theta - P.xi ^ 2 / 2) / y - P.kappa) =
        (P.xi ^ 2 / y - P.xi ^ 2 / (y+e)) / 2 := by
    unfold regularizedDrift
    field_simp [hy.ne', (add_pos hy he).ne'] <;> ring
  change |regularizedDrift P.kappa P.theta P.xi e y -
      ((P.kappa * P.theta - P.xi ^ 2 / 2)/y - P.kappa)| +
    |regularizedEta P.xi e y ^ 2 - P.xi ^ 2 / y| =
      3 * P.xi ^ 2 / 2 * (e / (y * (y+e)))
  rw [hb, regularized_eta_square P.xi e y he hy, abs_sub_comm (P.xi ^ 2 / (y+e)), h,
    abs_of_nonneg (div_nonneg h₀ (by norm_num)), abs_of_nonneg h₀]
  ring

private theorem cirLogCoefficientDefect_bound (P : CIRParameters) (n : ℕ) (z : ℝ) :
    cirLogCoefficientDefect P n z ≤ 3 * P.xi ^ 2 / 2 * (epsilon n * Real.exp (-2 * z)) := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  have he := epsilon_pos n
  rw [cirLogCoefficientDefect_formula, (inverseLog_substitutions z 0).2.1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change epsilon n / (y * (y+epsilon n)) ≤ epsilon n * (1 / y ^ 2)
  rw [one_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left he.le (sq_pos_of_pos hy)
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) hy.le)

private theorem cirLogCoefficientDefect_nonneg (P : CIRParameters) (n : ℕ) (z : ℝ) :
    0 ≤ cirLogCoefficientDefect P n z := by
  unfold cirLogCoefficientDefect
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Transfer time-integrated convergence of the inverse-square defect to both log-coordinate coefficient errors. -/
theorem cir_log_coefficient_defect_of_inverse_square_tendsto
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hiJ : let G := g0_approximation_family A P μ hpos hprice
      ∀ n : ℕ, Integrable (fun w : ℝ × (ℝ × ℝ) => epsilon n * Real.exp (-2*w.2.2))
        (compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel (G n).curve.law (G n).curve.continuous))
    (hJ : let G := g0_approximation_family A P μ hpos hprice
      Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), epsilon n * Real.exp (-2*w.2.2)
        ∂(compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel (G n).curve.law (G n).curve.continuous))
        atTop (𝓝 0)) :
    let G := g0_approximation_family A P μ hpos hprice
    let Ω := fun n => compactTimeMeasure A.T ⊗ₘ
      narrowContinuousKernel (G n).curve.law (G n).curve.continuous
    (∀ n, Integrable (fun w : ℝ × (ℝ × ℝ) => cirLogCoefficientDefect P n w.2.2) (Ω n)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), cirLogCoefficientDefect P n w.2.2 ∂(Ω n))
      atTop (𝓝 0) := by
  intro G Ω
  let C := 3 * P.xi ^ 2 / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hi (n : ℕ) : Integrable (fun w : ℝ × (ℝ × ℝ) => cirLogCoefficientDefect P n w.2.2) (Ω n) := by
    apply ((hiJ n).const_mul C).mono'
    · have hcont : Continuous (fun w : ℝ × (ℝ × ℝ) => cirLogCoefficientDefect P n w.2.2) := by
        simp_rw [cirLogCoefficientDefect_formula]
        have hE : Continuous (fun w : ℝ × (ℝ × ℝ) => Real.exp w.2.2) := by fun_prop
        exact continuous_const.mul (continuous_const.div (hE.mul (hE.add continuous_const))
          (fun _ => mul_ne_zero (Real.exp_pos _).ne' (add_pos (Real.exp_pos _) (epsilon_pos n)).ne'))
      exact hcont.aestronglyMeasurable
    · exact ae_of_all _ (fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cirLogCoefficientDefect_nonneg P n w.2.2)]
        exact cirLogCoefficientDefect_bound P n w.2.2)
  refine ⟨hi, ?_⟩
  have hupper (n : ℕ) :
      (∫ w : ℝ × (ℝ × ℝ), cirLogCoefficientDefect P n w.2.2 ∂(Ω n)) ≤
        C * (∫ w : ℝ × (ℝ × ℝ), epsilon n * Real.exp (-2*w.2.2) ∂(Ω n)) := by
    rw [← integral_const_mul]
    exact integral_mono (hi n) ((hiJ n).const_mul C) (fun w =>
      cirLogCoefficientDefect_bound P n w.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [mul_zero] using hJ.const_mul C)
    (fun n => integral_nonneg (fun w => cirLogCoefficientDefect_nonneg P n w.2.2)) hupper

/-- Both log-coordinate coefficient errors vanish in time-integrated L¹ on the
actual occupation measures. This uses the inverse-square budget only after
integration in time. -/
theorem cir_log_coefficient_defect_tendsto
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Ω := fun n => compactTimeMeasure A.T ⊗ₘ
      narrowContinuousKernel (G n).curve.law (G n).curve.continuous
    (∀ n, Integrable (fun w : ℝ × (ℝ × ℝ) => cirLogCoefficientDefect P n w.2.2) (Ω n)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), cirLogCoefficientDefect P n w.2.2 ∂(Ω n))
      atTop (𝓝 0) := by
  intro G Ω
  obtain ⟨B,hB,h⟩ := cir_integrated_defect A P μ hpos hprice hpositive hinverse

  have hi (n : ℕ) : Integrable (fun w : ℝ × (ℝ × ℝ) => epsilon n * Real.exp (-2*w.2.2))
      (Ω n) := (h n).1
  apply cir_log_coefficient_defect_of_inverse_square_tendsto A P μ hpos hprice hi
  have he : Tendsto epsilon atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  have ha := (cirDefectExponent_bounds P).1
  have hpow : Tendsto (fun n => epsilon n ^ cirDefectExponent P) atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ cirDefectExponent P) :=
      continuous_id.rpow_const (fun _ => Or.inr ha.le)
    change Tendsto ((fun x : ℝ => x ^ cirDefectExponent P) ∘ epsilon) atTop (𝓝 0)
    rw [← Real.zero_rpow (x := cirDefectExponent P) ha.ne']
    exact hc.continuousAt.tendsto.comp he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [mul_zero] using hpow.const_mul B)
    (fun n => integral_nonneg (fun _ => mul_nonneg (epsilon_pos n).le (Real.exp_pos _).le))
    (fun n => (h n).2)

end
end LSV.Heston
