/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAffineLaplaceAtIntervalExit
import DufetelleMath.MathematicalFinance.CIRPositiveIntervalExitExhaustion
import DufetelleMath.MathematicalFinance.CIRLocalFactorStrictPositivity
import DufetelleMath.MathematicalFinance.HestonCIRShapeFourMarginal

/-! Published inverse-moment bound from the actual local Heston factor equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace DufetelleMath.MathematicalFinance

open LSV

/-- The actual local Heston variance with the published entrance is positive
through the horizon and has terminal inverse moment at most fifty. The
backward affine tests are constructed from the same Brownian equation. -/
theorem integral_hestonFactor_inv_le_fifty_of_localIto
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) {W : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (X J : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (hInit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = 1/25)
    (hX : ∀ᵐ w ∂μ, ∀ t, X w t = X w ⟨0,le_rfl,hT.le⟩+J w t+
      ∫ s in Ioc 0 t.val,2*(1/25-X w (scalarTimeClamp d.T hT.le s)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t w => (1/5)*Real.sqrt (X w t))) J) :
    let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
    (∀ᵐ w ∂μ, ∀ t, 0 < X w t) ∧
      Integrable (fun w => (X w tT)⁻¹) μ ∧ (∫ w, (X w tT)⁻¹ ∂μ) ≤ 50 := by
  intro tT
  let I := Icc (0 : ℝ) d.T
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let ε (n : ℕ) := (1 / 50 : ℝ)*(1/((n : ℝ)+1))
  let L (n : ℕ) := (n : ℝ)+1
  let σ₀ (s : ℝ × ℝ) := (1/5 : ℝ)*Real.sqrt s.2
  let b₀ (s : ℝ × ℝ) := (2 : ℝ)*(1/25-s.2)
  let D (n : ℕ) := (1/5 : ℝ)*Real.sqrt (L n)
  let B (n : ℕ) := (2 : ℝ)*(1/25+L n)
  let τ (n : ℕ) (w : Ω) := scalarIntervalExit hT.le (ε n) (L n) (X w)
  have hL₁ (n : ℕ) : 1 ≤ L n := by dsimp only [L]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hε₁ (n : ℕ) : ε n ≤ 1 / 50 := by
    change (1 / 50 : ℝ)*(1/((n : ℝ)+1)) ≤ 1 / 50
    calc
      _ ≤ (1/50 : ℝ)*1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hL₁ n)) (by norm_num)
      _ = _ := mul_one _
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/50)
  have hL : Tendsto L atTop atTop := by
    simpa only [L] using (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hAnchor (n : ℕ) : (1 : ℝ) ∈ Icc (ε n) (L n) := ⟨(hε₁ n).trans (by norm_num),hL₁ n⟩
  have hEntrance (n : ℕ) : (1/25 : ℝ) ∈ Icc (ε n) (L n) :=
    ⟨(hε₁ n).trans (by norm_num),(by norm_num : (1/25 : ℝ) ≤ 1).trans (hL₁ n)⟩
  have hσm : Measurable σ₀ := (Real.continuous_sqrt.comp continuous_snd).measurable.const_mul _
  have hbm : Measurable b₀ := (measurable_const.sub measurable_snd).const_mul _
  have hσp : IsStronglyProgressive ℱ (fun t w => σ₀ (t.val,X w t)) := fun t =>
    (Real.continuous_sqrt.comp_stronglyMeasurable (hXa.isStronglyProgressive_of_continuous (fun w => (X w).continuous) t)).const_mul _
  have hD (n : ℕ) : 0 ≤ D n := by dsimp only [D]; positivity
  have hB (n : ℕ) : 0 ≤ B n := by dsimp only [B,L]; positivity
  have hLoc (n : ℕ) (t : ℝ) (_ : t ∈ Ioc 0 d.T) (y : ℝ) (hy : y ∈ Icc (ε n) (L n)) :
      |σ₀ (t,y)| ≤ D n ∧ |b₀ (t,y)| ≤ B n := by
    have hy₀ : 0 ≤ y := (hε n).le.trans hy.1
    have hs : 0 ≤ σ₀ (t,y) := by dsimp only [σ₀]; positivity
    refine ⟨?_,?_⟩
    · rw [abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2) (by norm_num)
    · change |(2 : ℝ)*(1/25-y)| ≤ _
      rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h := (abs_sub (1/25 : ℝ) y).trans
        (add_le_add (show |(1/25 : ℝ)| ≤ 1/25 by norm_num) ((abs_of_nonneg hy₀).trans_le hy.2))
      exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hCoef (t : ℝ) (_ : t ∈ Ioc 0 d.T) (y : ℝ) (hy : 0 < y) :
      (2/25 : ℝ)-2*y ≤ b₀ (t,y) ∧ (σ₀ (t,y))^2 ≤ (1/25)*y := by
    constructor
    · dsimp only [b₀]
      linarith
    · dsimp only [σ₀]
      rw [mul_pow,Real.sq_sqrt hy.le]
      norm_num
  have hInitPos : ∀ᵐ w ∂μ, 0 < X w t₀ := hInit.mono fun w hw => hw.symm ▸ (by norm_num : (0 : ℝ) < 1/25)
  have hInitI : Integrable (fun w => (X w t₀)^(-(1 : ℝ))) μ := by
    refine (integrable_const ((1/25 : ℝ)^(-(1 : ℝ)))).congr ?_
    filter_upwards [hInit] with w hw
    rw [hw]
  have hPos := cirLocalFactor_ae_strictlyPositive (hT := hT) hc W hW hWc X J hXa
    σ₀ b₀ hσm hbm hσp hX hJ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : ((1 : ℝ)+1)*(1/25) ≤ 2*(2/25)) hCoef
    ε L hε hε₀ hL hAnchor D B hD hB hLoc hInitPos hInitI
  have hEnd : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n w).val = d.T := by
    filter_upwards [hPos] with w hw
    exact eventually_atTop.1 (cirEventually_intervalExit_eq_horizon_of_positive hT.le (X w) hw ε L hε₀ hL)
  refine ⟨hPos,integral_hestonFactor_inv_le_fifty_of_stopped_tests hT.le (fun t w => X w t) hXa
    hPos hInit τ hEnd ?_⟩
  intro z hz n
  exact cirAffineLaplace_martingale_at_intervalExit (hT := hT) hc hW hWc X J hXa
    (by norm_num : (0 : ℝ) < 2) hz.le (by norm_num : (4 : ℝ)*(1/5)^2/2 = 2*(1/25))
    (hε n).le (hAnchor n) hX hJ (hInit.mono fun w hw => hw.symm ▸ hEntrance n)

end DufetelleMath.MathematicalFinance
