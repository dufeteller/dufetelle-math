/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ExponentialOUProductObstruction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Failure of the exponential-factor multiplier estimate in Gaussian energy. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ContDiff Topology

namespace DufetelleMath.MathematicalFinance

private theorem gaussianPDF_tail_fixed_strip_bounds {v : ℝ≥0} (hv : v ≠ 0)
    {R δ y : ℝ} (hR : 0 ≤ R) (hy : y ∈ Icc R (R+δ)) :
    Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ)))*gaussianPDFReal 0 v R ≤ gaussianPDFReal 0 v y ∧
      gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v R := by
  have hy₀ : 0 ≤ y := hR.trans hy.1
  have hSqLow : R^2 ≤ y^2 := pow_le_pow_left₀ hR hy.1 2
  have hSqHigh : y^2 ≤ (R+δ)^2 := pow_le_pow_left₀ hy₀ hy.2 2
  simp only [gaussianPDFReal,sub_zero]
  constructor
  · rw [mul_left_comm,← Real.exp_add,← add_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by nlinarith only [hSqHigh]) (by positivity))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hSqLow) (by positivity))) (by positivity)

/-- The exponentially weighted norm is not controlled by the Gaussian
Sobolev norm when the tilt is positive. The witnesses translate a single
smooth compact bump of fixed width smaller than `tilt * variance`. -/
theorem not_expOUGaussian_energyMultiplier_bound_pos {v : ℝ≥0} (hv : v ≠ 0)
    {tilt : ℝ} (hTilt : 0 < tilt) {K : ℝ} (hK : 0 ≤ K) :
    ¬ ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ y, Real.exp (tilt*y)*(u y)^2*gaussianPDFReal 0 v y) ≤
        K*(∫ y, ((u y)^2+(deriv u y)^2)*gaussianPDFReal 0 v y) := by
  intro hBound
  have hv₀ : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let δ := tilt*(v:ℝ)/2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let ψ : ContDiffBump (δ/2) := ⟨δ/8,δ/4,by positivity,by linarith⟩
  have hψ : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hψ1 : ContDiff ℝ 1 ψ := ψ.contDiff
  obtain ⟨C,hC⟩ := hψ1.continuous_deriv_one.bounded_above_of_compact_support ψ.hasCompactSupport.deriv
  let G := fun R : ℝ => Real.exp (-(δ^2/(2*(v:ℝ))))*Real.exp (tilt/2*R)
  have hG : Tendsto G atTop atTop := by
    have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show 0 < tilt/2 by positivity))
    exact h.const_mul_atTop (Real.exp_pos _)
  obtain ⟨R,hR,hGrowth⟩ := ((eventually_ge_atTop (0:ℝ)).and (hG.eventually_gt_atTop (4*K*(1+C^2)))).exists
  let u := fun y : ℝ => ψ (y-R)
  have hu : ContDiff ℝ ∞ u := hψ.comp (by fun_prop)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hu' (y : ℝ) : deriv u y = deriv ψ (y-R) := by
    have h := (hψ1.differentiable (by norm_num) (y-R)).hasDerivAt
    have hShift : HasDerivAt (fun z : ℝ => z-R) 1 y := (hasDerivAt_id y).sub_const R
    have he := (h.scomp y hShift).deriv
    simpa only [Function.comp_def,mul_one,one_smul,u] using he
  have hSupport : Function.support u ⊆ Icc (R+δ/4) (R+3*δ/4) := by
    intro y hy
    have hψMem : y-R ∈ Function.support ψ := hy
    rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hψMem
    change -(δ/4) < y-R-δ/2 ∧ y-R-δ/2 < δ/4 at hψMem
    exact ⟨by linarith only [hψMem.1],by linarith only [hψMem.2]⟩
  have hCS : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hSupport
  have hTS : tsupport u ⊆ Icc (R+δ/4) (R+3*δ/4) := closure_minimal hSupport isClosed_Icc
  have hZero (y : ℝ) (hy : y ∉ Ioc R (R+δ)) : u y = 0 ∧ deriv u y = 0 := by
    have hn : y ∉ tsupport u := fun hm => hy ⟨by linarith only [(hTS hm).1,hδ],by linarith only [(hTS hm).2,hδ]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn⟩
  have hOne (y : ℝ) (hy : y ∈ Icc (R+3*δ/8) (R+5*δ/8)) : u y = 1 := by
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(δ/8) ≤ y-R-δ/2 ∧ y-R-δ/2 ≤ δ/8
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hU (y : ℝ) : (u y)^2 ≤ 1 := by
    have h : |u y| ≤ 1 := (abs_of_nonneg ψ.nonneg).le.trans ψ.le_one
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hDU (y : ℝ) : (deriv u y)^2 ≤ C^2 := by
    rw [hu' y]
    have h := hC (y-R)
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  let π := gaussianPDFReal 0 v
  let numerator := fun y => Real.exp (tilt*y)*(u y)^2*π y
  let denominator := fun y => ((u y)^2+(deriv u y)^2)*π y
  have hπ : Continuous π := by unfold π gaussianPDFReal; fun_prop
  have hN : Continuous numerator := by dsimp only [numerator]; fun_prop
  have hDen : Continuous denominator := by dsimp only [denominator]; exact
    ((hu.continuous.pow 2).add (hu1.continuous_deriv_one.pow 2)).mul hπ
  have hnCS : HasCompactSupport numerator := by
    refine hCS.mono' ?_
    intro y hy
    by_contra hn
    have he := image_eq_zero_of_notMem_tsupport hn
    exact hy (by simp [numerator,he])
  have hnI : Integrable numerator := hN.integrable_of_hasCompactSupport hnCS
  have hDenUpper : (∫ y, denominator y) ≤ δ*((1+C^2)*π R) := by
    have he : R ≤ R+δ := by linarith
    have hExact : (∫ y in R..R+δ, denominator y) = (∫ y, denominator y) := by
      rw [intervalIntegral.integral_of_le he]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      obtain ⟨hu₀,hd₀⟩ := hZero y hy
      simp only [denominator,hu₀,hd₀,zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul]
    have hdI : IntervalIntegrable denominator volume R (R+δ) := hDen.intervalIntegrable R (R+δ)
    have h := intervalIntegral.integral_mono_on he hdI
      (intervalIntegrable_const (c := (1+C^2)*π R)) (fun y hy => ?_)
    · rwa [hExact,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at h
    · exact mul_le_mul (add_le_add (hU y) (hDU y)) (gaussianPDF_tail_fixed_strip_bounds hv hR hy).2
        (gaussianPDFReal_nonneg _ _ _) (by positivity)
  have hNumLower : (δ/4)*(Real.exp (tilt*R)*(Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ)))*π R)) ≤
      ∫ y, numerator y := by
    let L := R+3*δ/8
    let U := R+5*δ/8
    have hLU : L ≤ U := by dsimp only [L,U]; linarith
    have hLen : U-L = δ/4 := by dsimp only [L,U]; ring
    have hNI : IntervalIntegrable numerator volume L U := hN.intervalIntegrable L U
    have h := intervalIntegral.integral_mono_on hLU
      (intervalIntegrable_const (c := Real.exp (tilt*R)*(Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ)))*π R)))
      hNI (fun y hy => ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul,hLen,intervalIntegral.integral_of_le hLU] at h
      exact h.trans (setIntegral_le_integral hnI (ae_of_all _ fun y =>
        mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (gaussianPDFReal_nonneg _ _ _)))
    · have hy' : y ∈ Icc R (R+δ) := ⟨by linarith only [show L ≤ y from hy.1,hδ,show L = R+3*δ/8 from rfl],
        by linarith only [show y ≤ U from hy.2,hδ,show U = R+5*δ/8 from rfl]⟩
      simp only [numerator,hOne y hy,one_pow,mul_one]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy'.1 hTilt.le))
        (gaussianPDF_tail_fixed_strip_bounds hv hR hy').1
        (mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg _ _ _)) (Real.exp_nonneg _)
  have hp : 0 < π R := gaussianPDFReal_pos _ _ _ hv
  have hExp : Real.exp (tilt*R)*Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ))) = G R := by
    rw [← Real.exp_add]
    dsimp only [G]
    rw [← Real.exp_add]
    congr 1
    dsimp only [δ]
    field_simp
    ring
  have hStrict : K*(δ*((1+C^2)*π R)) < (δ/4)*(Real.exp (tilt*R)*(Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ)))*π R)) := by
    rw [← mul_assoc (Real.exp (tilt*R)) (Real.exp (-(2*R*δ+δ^2)/(2*(v:ℝ)))) (π R),hExp]
    have hh := mul_lt_mul_of_pos_right hGrowth (show 0 < (δ/4)*π R by positivity)
    convert hh using 1 <;> ring
  exact (not_lt_of_ge (hBound u hu hCS)) ((mul_le_mul_of_nonneg_left hDenUpper hK).trans_lt (hStrict.trans_le hNumLower))

private theorem integral_gaussianEnergy_reflect (f : ℝ → ℝ) :
    (∫ y, f (-y)) = ∫ y, f y := by
  have h := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding.integral_map (μ := volume) f
  change (∫ y, f y ∂Measure.map (fun x : ℝ => -x) volume) = (∫ y, f (-y)) at h
  rw [Measure.map_neg_eq_self] at h
  exact h.symm

/-- For either sign of nonzero exponential tilt there is no uniform
multiplier bound by Gaussian energy, even for smooth compact tests. -/
theorem not_expOUGaussian_energyMultiplier_bound {v : ℝ≥0} (hv : v ≠ 0)
    {tilt : ℝ} (hTilt : tilt ≠ 0) (K : ℝ) :
    ¬ ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ y, Real.exp (tilt*y)*(u y)^2*gaussianPDFReal 0 v y) ≤
        K*(∫ y, ((u y)^2+(deriv u y)^2)*gaussianPDFReal 0 v y) := by
  intro h
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  have hC' (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hCS : HasCompactSupport u) :
      (∫ y, Real.exp (tilt*y)*(u y)^2*gaussianPDFReal 0 v y) ≤
        C*(∫ y, ((u y)^2+(deriv u y)^2)*gaussianPDFReal 0 v y) :=
    (h u hu hCS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun y => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianPDFReal_nonneg _ _ _)))
  rcases hTilt.lt_or_gt with hNeg | hPos
  · apply not_expOUGaussian_energyMultiplier_bound_pos hv (neg_pos.mpr hNeg) hC
    intro u hu hCS
    let r := fun y : ℝ => u (-y)
    have hr : ContDiff ℝ ∞ r := hu.comp contDiff_neg
    have hrCS : HasCompactSupport r := hCS.comp_homeomorph (Homeomorph.neg ℝ)
    have hd (y : ℝ) : deriv r y = -deriv u (-y) := by
      have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast (show (1:ℕ∞) ≤ ⊤ from le_top))
      have hNegId : HasDerivAt (fun y : ℝ => -y) (-1) y := by
        simpa only [neg_one_mul,mul_one,id_eq] using (hasDerivAt_id y).const_mul (-1)
      have he := ((hu1.differentiable (by norm_num) (-y)).hasDerivAt.scomp y hNegId).deriv
      simpa only [Function.comp_def,neg_one_smul,r] using he
    have hπ (y : ℝ) : gaussianPDFReal 0 v (-y) = gaussianPDFReal 0 v y := by
      simp only [gaussianPDFReal,sub_zero,neg_sq]
    have hn (y : ℝ) : Real.exp (tilt*y)*(r y)^2*gaussianPDFReal 0 v y =
        Real.exp ((-tilt)*(-y))*(u (-y))^2*gaussianPDFReal 0 v (-y) := by
      simp only [r,neg_mul,mul_neg,neg_neg,hπ]
    have he (y : ℝ) : ((r y)^2+(deriv r y)^2)*gaussianPDFReal 0 v y =
        ((u (-y))^2+(deriv u (-y))^2)*gaussianPDFReal 0 v (-y) := by
      simp only [r,hd,neg_sq,hπ]
    have hp := hC' r hr hrCS
    simp_rw [hn,he] at hp
    rw [integral_gaussianEnergy_reflect (fun y => Real.exp ((-tilt)*y)*(u y)^2*gaussianPDFReal 0 v y),
      integral_gaussianEnergy_reflect (fun y => ((u y)^2+(deriv u y)^2)*gaussianPDFReal 0 v y)] at hp
    exact hp
  · exact not_expOUGaussian_energyMultiplier_bound_pos hv hPos hC hC'

/-- The multiplier obstruction holds for a Gaussian of arbitrary mean.
Translating the smooth test changes the weighted norm only by a fixed
positive exponential multiplier. -/
theorem not_expOUGaussian_energyMultiplier_bound_mean {v : ℝ≥0} (hv : v ≠ 0)
    {tilt : ℝ} (hTilt : tilt ≠ 0) (m K : ℝ) :
    ¬ ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ y, Real.exp (tilt*y)*(u y)^2*gaussianPDFReal m v y) ≤
        K*(∫ y, ((u y)^2+(deriv u y)^2)*gaussianPDFReal m v y) := by
  intro h
  let shift := Real.exp (tilt*m)
  have hs : 0 < shift := Real.exp_pos _
  apply not_expOUGaussian_energyMultiplier_bound hv hTilt (K/shift)
  intro u hu hCS
  let r := fun y : ℝ => u (y-m)
  have hr : ContDiff ℝ ∞ r := hu.comp (by fun_prop)
  have hrCS : HasCompactSupport r := hCS.comp_homeomorph (Homeomorph.subRight m)
  have hd (y : ℝ) : deriv r y = deriv u (y-m) := by
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast (show (1:ℕ∞) ≤ ⊤ from le_top))
    have he := ((hu1.differentiable (by norm_num) (y-m)).hasDerivAt.scomp y ((hasDerivAt_id y).sub_const m)).deriv
    simpa only [Function.comp_def,one_smul,id_eq,r] using he
  let N := fun y => Real.exp (tilt*y)*(r y)^2*gaussianPDFReal m v y
  let E := fun y => ((r y)^2+(deriv r y)^2)*gaussianPDFReal m v y
  have hn (y : ℝ) : N (y+m) = shift*(Real.exp (tilt*y)*(u y)^2*gaussianPDFReal 0 v y) := by
    rw [show N (y+m) = Real.exp (tilt*(y+m))*(u (y+m-m))^2*gaussianPDFReal m v (y+m) from rfl,
      add_sub_cancel_right,gaussianPDFReal_add,sub_self,mul_add,Real.exp_add]
    dsimp only [shift]
    ring
  have he (y : ℝ) : E (y+m) = ((u y)^2+(deriv u y)^2)*gaussianPDFReal 0 v y := by
    simp only [E,r,hd,add_sub_cancel_right,gaussianPDFReal_add,sub_self]
  have hb : (∫ y, N y) ≤ K*(∫ y, E y) := h r hr hrCS
  rw [← integral_add_right_eq_self N m,← integral_add_right_eq_self E m] at hb
  simp_rw [hn,he,integral_const_mul] at hb
  apply (mul_le_mul_iff_right₀ hs).mp
  have hScale (x : ℝ) : shift*(K/shift*x) = K*x := by field_simp
  rw [hScale]
  exact hb

/-- The compensating profile computed from an exponential tilt of a Gaussian
with mean `m`. The normalized tilted density has mean `m + tilt * v`. -/
noncomputable def expOUCompensatingFactorAtMean (v : ℝ≥0) (m tilt y : ℝ) : ℝ :=
  (∫ z in Iic y, gaussianPDFReal m v z-gaussianPDFReal (m+tilt*(v:ℝ)) v z) / gaussianPDFReal m v y

/-- The actual compensation at an arbitrary Gaussian mean is the centred
one in shifted coordinates. -/
theorem expOUCompensatingFactorAtMean_eq (v : ℝ≥0) (m tilt y : ℝ) :
    expOUCompensatingFactorAtMean v m tilt y = expOUCompensatingFactor v tilt (y-m) := by
  let d := fun z => gaussianPDFReal m v z-gaussianPDFReal (m+tilt*(v:ℝ)) v z
  have h := (Homeomorph.addRight m).isClosedEmbedding.measurableEmbedding.setIntegral_map
    (μ := volume) d (Iic y)
  change (∫ x in Iic y, d x ∂Measure.map (fun x : ℝ => x+m) volume) =
    ∫ x in (fun x : ℝ => x+m) ⁻¹' Iic y, d (x+m) at h
  have hSet : (fun x : ℝ => x+m) ⁻¹' Iic y = Iic (y-m) := by
    ext x
    change x+m ≤ y ↔ x ≤ y-m
    exact le_sub_iff_add_le.symm
  rw [map_add_right_eq_self,hSet] at h
  have he (z : ℝ) : d (z+m) = gaussianPDFReal 0 v z-gaussianPDFReal (tilt*(v:ℝ)) v z := by
    simp only [d,gaussianPDFReal_add,sub_self]
    rw [show m+tilt*(v:ℝ)-m = tilt*(v:ℝ) by ring]
  simp_rw [he] at h
  rw [expOUCompensatingFactorAtMean,expOUCompensatingFactor,gaussianPDFReal_sub,zero_add]
  exact congrArg (· / gaussianPDFReal m v y) h

/-- Nonzero exponential tilt rules out bounded product compensation at any
Gaussian mean, with the normalized variance factor at that mean. -/
theorem not_expOUCompensatingFactorAtMean_bounded {v : ℝ≥0} (hv : v ≠ 0)
    {tilt D : ℝ} (hTilt : tilt ≠ 0) (hD : D ≠ 0) (m C : ℝ) :
    ¬ ∀ y, |D*expOUCompensatingFactorAtMean v m tilt y| ≤
      C*Real.sqrt (expOUNormalizedVariance v tilt (y-m)) := by
  intro h
  apply not_expOUCompensatingFactor_bounded hv hTilt hD C
  intro z
  simpa only [expOUCompensatingFactorAtMean_eq,add_sub_cancel_right] using h (z+m)

end DufetelleMath.MathematicalFinance
