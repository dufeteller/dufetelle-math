/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PowerEvolution
import LSV.PositiveFactor.Scaffold.RegularizedPointwise
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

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

private theorem inverseDefect_fraction (ε z α : ℝ)
    (he : 0 < ε) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ε / (Real.exp z * (Real.exp z + ε)) ≤
      ε ^ α * Real.exp (-(1 + α) * z) := by
  refine (regularization_defect_power_bound ε (Real.exp z) α (Real.exp_pos _) he hα hα1).trans_eq ?_
  rw [Real.div_rpow he.le (Real.exp_pos _).le, (inverseLog_substitutions z α).2.2,
    Real.inv_rpow (Real.exp_pos _).le]
  ring

/-- Generator residual for the actual log coefficients of P1/P2. -/
theorem positive_inverse_defect_source (a₀ b₀ S μ s ε α z : ℝ)
    (he : 0 < ε) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hs : 0 ≤ s) (hS : s ≤ S)
    (hμ : a₀-b₀*Real.exp z ≤ μ) :
    ε*((positiveLogDrift μ s ε (Real.exp z)*(-1)+
        positiveLogEta s ε (Real.exp z)^2/2*(-1)^2)*Real.exp (-1*z)) ≤
      -a₀*(ε*Real.exp (-2*z))+b₀*ε*Real.exp (-1*z)+S^2*ε^α*Real.exp (-(1+α)*z) := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  have hsq : s^2 ≤ S^2 := (sq_le_sq₀ hs (hs.trans hS)).2 hS
  have hfrac := inverseDefect_fraction ε z α he hα hα1
  obtain ⟨h₁,h₂,_⟩ := inverseLog_substitutions z α
  have hident : ε*((positiveLogDrift μ s ε y*(-1)+
      positiveLogEta s ε y^2/2*(-1)^2)*Real.exp (-1*z)) =
      -μ*(ε/y^2)+s^2*(ε/(y*(y+ε))) := by
    rw [h₁,positiveLogDrift,positiveLogEta_sq s ε y hy he.le]
    change ε*(((μ/y-s^2/(y+ε)/2)*(-1)+s^2/(y+ε)/2*(-1)^2)*(1/y)) = _
    field_simp [hy.ne',(add_pos hy he).ne'] <;> ring
  have hμ' := mul_le_mul_of_nonpos_right hμ (neg_nonpos.mpr (show 0 ≤ ε/y^2 by positivity))
  have hdiff := mul_le_mul_of_nonneg_right hsq (show 0 ≤ ε/(y*(y+ε)) by positivity)
  have hdiff' := mul_le_mul_of_nonneg_left hfrac (sq_nonneg S)
  rw [hident,h₁,h₂]
  change -μ*(ε/y^2)+s^2*(ε/(y*(y+ε))) ≤
    -a₀*(ε*(1/y^2))+b₀*ε*(1/y)+S^2*ε^α*Real.exp (-(1+α)*z)
  have hycancel : y*(ε/y^2) = ε*(1/y) := by field_simp [hy.ne'] <;> ring
  have hd : (a₀-b₀*y)*(-(ε/y^2)) = -a₀*(ε*(1/y^2))+b₀*ε*(1/y) := by
    rw [show (a₀-b₀*y)*(-(ε/y^2)) = -a₀*(ε/y^2)+b₀*(y*(ε/y^2)) by ring,hycancel]
    ring
  rw [hd] at hμ'
  nlinarith only [hμ',hdiff,hdiff']

theorem curve_occupation_exponential_bound
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ : Measure (ℝ × ℝ)))
    (c N : ℝ)
    (hN : ∀ t ∈ Icc 0 d.T, (∫ z, Real.exp (c * z.2) ∂(Q.law t : Measure (ℝ × ℝ))) ≤ N) :
    (∫ w : ℝ × (ℝ × ℝ), Real.exp (c * w.2.2) ∂((compactTimeMeasure d.T) ⊗ₘ
      narrowContinuousKernel Q.law Q.continuous)) ≤ d.T * N := by
  rw [Measure.integral_compProd (curve_factor_exponential_occupation Q hlampos hi₀ c)]
  have hi := (Measure.integrable_compProd_iff (by fun_prop :
      AEStronglyMeasurable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2))
        ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel Q.law Q.continuous))).mp
      (curve_factor_exponential_occupation Q hlampos hi₀ c)
  have hI : Integrable (fun t => ∫ z : ℝ × ℝ, Real.exp (c * z.2)
      ∂(Q.law t : Measure (ℝ × ℝ))) (compactTimeMeasure d.T) := by
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hi
    exact hi.2
  calc
    _ ≤ ∫ _ : ℝ, N ∂(compactTimeMeasure d.T) := by
      apply integral_mono_ae hI (integrable_const N)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := d.T))]
        with t ht
      exact hN t ht
    _ = _ := by
      simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, hT.le]

/-- Actual compensated inverse-square estimate. The residual inequality
comes from the pointwise calculation of P1/P2. The inverse second moment
is used only for integrability at a fixed n, never as a uniform bound. -/
theorem curve_inverse_square_defect
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes Q)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ : Measure (ℝ × ℝ)))
    (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hDrift : ∀ t ∈ Icc 0 d.T, ∀ z : ℝ, |d.b (t,z)| ≤ K₀+K₁*Real.exp (-z))
    (a₀ b₀ S ε α : ℝ) (he : 0 < ε)
    (hSource : ∀ t ∈ Icc 0 d.T, ∀ z : ℝ,
      ε*((d.b (t,z)*(-1)+d.eta (t,z)^2/2*(-1)^2)*Real.exp (-1*z)) ≤
        -a₀*(ε*Real.exp (-2*z))+b₀*ε*Real.exp (-1*z)+S^2*ε^α*Real.exp (-(1+α)*z)) :
    let Ω := compactTimeMeasure d.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
    a₀*(∫ w : ℝ × (ℝ × ℝ), ε*Real.exp (-2*w.2.2) ∂Ω) ≤
      ε*(∫ z, Real.exp (-1*z.2) ∂(μ : Measure (ℝ × ℝ))) +
      b₀*ε*(∫ w : ℝ × (ℝ × ℝ), Real.exp (-1*w.2.2) ∂Ω) +
      S^2*ε^α*(∫ w : ℝ × (ℝ × ℝ), Real.exp (-(1+α)*w.2.2) ∂Ω) := by
  intro Ω
  let f := fun (c : ℝ) (w : ℝ × (ℝ × ℝ)) => Real.exp (c * w.2.2)
  let L := fun w : ℝ × (ℝ × ℝ) =>
    (d.b (w.1,w.2.2) * (-1) + d.eta (w.1,w.2.2) ^ 2 / 2 * (-1) ^ 2) * f (-1) w
  let J := ∫ w, ε * f (-2) w ∂Ω
  let M₀ := ∫ z : ℝ × ℝ, Real.exp (-1 * z.2) ∂(μ : Measure (ℝ × ℝ))
  let Mₜ := ∫ z : ℝ × ℝ, Real.exp (-1 * z.2) ∂(Q.law d.T : Measure (ℝ × ℝ))
  have hmₜ : 0 ≤ Mₜ := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hi (c : ℝ) : Integrable (f c) Ω :=
    curve_factor_exponential_occupation Q hlampos hi₀ c
  have hJi : Integrable (fun w => ε * f (-2) w) Ω := (hi (-2)).const_mul ε
  have ht : d.T ∈ Icc 0 d.T := ⟨hT.le,le_rfl⟩
  obtain ⟨hLi, hE⟩ := curve_log_power_evolution Q H hlampos hi₀ K₀ K₁ hK₀ hK₁ hDrift (-1) d.T ht
  change Integrable L (volume.restrict (Ioc 0 d.T) ⊗ₘ
    narrowContinuousKernel Q.law Q.continuous) at hLi
  have hL : Integrable L Ω := by
    rw [restrict_Ioc_eq_restrict_Icc] at hLi
    exact hLi
  have heq : Mₜ = M₀ + ∫ w, L w ∂Ω := by
    rw [intervalIntegral.integral_of_le hT.le] at hE
    change Mₜ = M₀ + ∫ s in Ioc 0 d.T, ∫ z, L (s,z) ∂(narrowContinuousKernel
      Q.law Q.continuous s) at hE
    rw [← Measure.integral_compProd hLi, restrict_Ioc_eq_restrict_Icc] at hE
    exact hE
  let R := fun w => -a₀ * (ε * f (-2) w) +
    b₀ * ε * f (-1) w + S ^ 2 * ε ^ α * f (-(1 + α)) w
  have hr₀ : Integrable (fun w => -a₀ * (ε * f (-2) w)) Ω :=
    hJi.const_mul _
  have hr₁ : Integrable (fun w => b₀ * ε * f (-1) w) Ω := (hi (-1)).const_mul _
  have hrα : Integrable (fun w => S ^ 2 * ε ^ α * f (-(1 + α)) w) Ω :=
    (hi (-(1 + α))).const_mul _
  have hLR : (∫ w, ε * L w ∂Ω) ≤ ∫ w, R w ∂Ω := by
    apply integral_mono_ae (hL.const_mul ε) ((hr₀.add hr₁).add hrα)
    have hmem : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 d.T := by
      apply Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
      exact ae_restrict_mem measurableSet_Icc
    exact hmem.mono (fun w hw => hSource w.1 hw w.2.2)
  rw [integral_const_mul, show (∫ w, R w ∂Ω) =
        -a₀ * J + b₀ * ε * (∫ w, f (-1) w ∂Ω) +
          S ^ 2 * ε ^ α * (∫ w, f (-(1 + α)) w ∂Ω) by
      have hsum := integral_add (hr₀.add hr₁) hrα
      change (∫ w, R w ∂Ω) = (∫ w, -a₀ * (ε * f (-2) w) +
        b₀ * ε * f (-1) w ∂Ω) + ∫ w, S ^ 2 * ε ^ α * f (-(1 + α)) w ∂Ω at hsum
      rw [hsum, integral_add hr₀ hr₁]
      simp only [J, integral_const_mul]] at hLR
  change a₀ * J ≤ ε * M₀ + b₀ * ε * _ + S^2 * ε^α * _
  have hLval : (∫ w, L w ∂Ω) = Mₜ - M₀ := by linarith only [heq]
  rw [hLval, mul_sub] at hLR
  linarith only [hLR, mul_nonneg he.le hmₜ]


end
end LSV.PositiveFactor.Scaffold
