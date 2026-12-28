/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGaussianPriceJets
import DufetelleMath.MathematicalFinance.CIRLocalBaseGarding
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGardingInputs

/-! Correlation representations of the two frozen reference covariances. -/

open Set MeasureTheory
open scoped NNReal ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀

private theorem exists_cirFrozenCorrelation (hT : 0 ≤ T) (hTT₀ : T ≤ T₀)
    (a ν rate ξ : ℝ) (c ρ : I → ℝ → ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (hd : ∀ t, Differentiable ℝ (ρ t)) (M : ℝ) (hM : ∀ t x, ‖deriv (ρ t) x‖ ≤ M)
    (he : ∀ t x, c t x = ρ t x * ξ * Real.sqrt (rate/ν*a)) :
    ∃ R : ℝ × ℝ → ℝ, Measurable R ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, |R z| ≤ r) ∧
      (∃ K : ℝ≥0, ∀ t, LipschitzWith K (fun x => R (t,x))) ∧
      ∀ t x, c (initialIntervalTimeInclusion hTT₀ (clampTimeInterval hT t)) x =
        R (t,x)*ξ*Real.sqrt (rate/ν*a) := by
  let u := (initialIntervalTimeInclusion hTT₀).comp (clampTimeInterval hT)
  let R (z : ℝ × ℝ) := ρ (u z.1) z.2
  have hL (t : ℝ) : LipschitzWith M.toNNReal (fun x => R (t,x)) := by
    refine lipschitzWith_of_nnnorm_deriv_le (hd (u t)) ?_
    intro x
    exact NNReal.coe_le_coe.mp ((hM (u t) x).trans (Real.le_coe_toNNReal M))
  have hc : Continuous R :=
    continuous_prod_of_continuous_lipschitzWith' R M.toNNReal hL (fun x => (ht x).comp u.continuous)
  exact ⟨R,hc.measurable,⟨r,hr₀,hr₁,fun z => hρb (u z.1) z.2⟩,
    ⟨M.toNNReal,hL⟩,fun t x => he (u t) x⟩

section Gaussian

variable (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)

/-- A positive threshold fixed before the price order, retaining the local
reference threshold and the correlation bound of one half. -/
noncomputable def cirCompensatedGaussianFrozenCap : ℝ :=
  min (cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (exists_cirCompensatedGaussianGardingInputs hb.le hν hξ hr).choose

theorem cirCompensatedGaussianFrozenCap_pos :
    0 < cirCompensatedGaussianFrozenCap hb hν hr hξ := by
  refine lt_min (cirCompensatedGaussianLocalBaseCap_pos hb hν hr hξ) ?_
  obtain ⟨_,_,_,hp,_⟩ := (exists_cirCompensatedGaussianGardingInputs hb.le hν hξ hr).choose_spec
  exact hp

theorem cirCompensatedGaussianFrozenCap_le :
    cirCompensatedGaussianFrozenCap hb hν hr hξ ≤ cirCompensatedGaussianLocalBaseCap hb hν hr hξ :=
  min_le_left _ _

/-- The compensated Gaussian covariance on every shorter horizon has a
uniformly subunit, spatially Lipschitz correlation on the whole time-price plane. -/
theorem cirCompensatedGaussian_frozenCorrelation (ha : 0 < a)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hTT₀ : T ≤ T₀) :
    let c := fun z : I => cirGaussianCovarianceJet ha.le hb.le hT₀ ν 0 z.val
    ∃ R : ℝ × ℝ → ℝ, Measurable R ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, |R z| ≤ r) ∧
      (∃ K : ℝ≥0, ∀ t, LipschitzWith K (fun x => R (t,x))) ∧
      ∀ t x, c (initialIntervalTimeInclusion hTT₀ (clampTimeInterval hT t)) x =
        R (t,x)*ξ*Real.sqrt (rate/ν*a) := by
  intro c
  have H := exists_cirCompensatedGaussianGardingInputs hb.le hν hξ hr
  have hA : a ≤ H.choose := ha₀.le.trans (min_le_right _ _)
  obtain ⟨_,M,_,_,_,_,_,_,_,hbound⟩ := H.choose_spec
  let ρ := cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate)
  refine exists_cirFrozenCorrelation hT hTT₀ a ν rate ξ c (fun t x => ρ t x)
    (r := 1/2) (by norm_num) (by norm_num) (fun x => ρ.continuous.eval continuous_const)
    (fun t x => (hbound ha hA t x 0).2.1) ?_ M ?_ ?_
  · intro t
    exact (contDiff_cirGaussianCompensatedCorrelationPath ha.le hb.le ν ξ (ν/rate) t).differentiable
      (by norm_num)
  · intro t x
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound ha hA t x 0).2.2.1
  intro t x
  unfold c
  rw [cirGaussianCovarianceJet_zero ha hb.le hT₀ (zero_lt_one.trans hν) hr hξ,projIcc_val]
  change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t x = _
  rw [mul_comm (rate/ν) a, Real.sqrt_mul ha.le]
  ring

end Gaussian

/-- Pointwise time continuity and the bounded first price derivative of the
stationary correlation suffice on each shorter horizon. -/
theorem cirPointwiseStationary_frozenCorrelation (ν rate a ξ : ℝ)
    (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hTT₀ : T ≤ T₀)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : I → ℝ → ℝ)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (s : ℕ) {M : ℝ}
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let c := fun z : I => cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ 0 z.val
    ∃ R : ℝ × ℝ → ℝ, Measurable R ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, |R z| ≤ r) ∧
      (∃ K : ℝ≥0, ∀ t, LipschitzWith K (fun x => R (t,x))) ∧
      ∀ t x, c (initialIntervalTimeInclusion hTT₀ (clampTimeInterval hT t)) x =
        R (t,x)*ξ*Real.sqrt (rate/ν*a) := by
  intro c
  refine exists_cirFrozenCorrelation hT hTT₀ a ν rate ξ c ρ hr₀ hr₁ ht hρb ?_ M ?_ ?_
  · simpa only [iteratedDeriv_zero] using hρ 0 (by omega)
  · simpa only [iteratedDeriv_one] using hρB 1 (by omega)
  intro t x
  unfold c
  rw [cirPointwiseCovarianceJet_zero,clampTimeInterval_apply_of_mem hT₀ t.prop,Subtype.eta,
    mul_div_assoc,mul_comm a (rate/ν)]

end DufetelleMath.MathematicalFinance
