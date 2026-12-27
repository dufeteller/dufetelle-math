/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothControlLineExtension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra

/-! Positive smooth extensions of affine variance-clock height lines. -/

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A positive band on an affine height segment extends to a smooth
parameterization on the real line. The extension agrees locally at both
ends of the physical segment and keeps a positive uniform lower bound. -/
theorem exists_smooth_varianceClock_height_line
    {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (u k : C(I,ℝ)) {lo hi : ℝ} (hlo : 0 < lo)
    (hu : ∀ s, lo ≤ u s ∧ u s ≤ hi) (hu₁ : ∀ s, lo ≤ u s+k s ∧ u s+k s ≤ hi) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, χ =ᶠ[𝓝 t] id) ∧
      ∀ t s, lo/2 ≤ (u+χ t • k) s ∧ (u+χ t • k) s ≤ hi+lo/2 := by
  let ε := (lo/2)/(1+‖k‖)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨χ,hχ,hBand,hId⟩ := DufetelleMath.Analysis.exists_smooth_control_line_extension hε
  refine ⟨χ,hχ,hId,fun t s => ?_⟩
  let τ := max (0 : ℝ) (min 1 (χ t))
  have hTau₀ : 0 ≤ τ := le_max_left _ _
  have hTau₁ : τ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hTau : |χ t-τ| ≤ ε := by
    obtain ⟨hlo',hhi'⟩ := hBand t
    rcases le_total (χ t) 0 with ht | ht
    · have hTauEq : τ = 0 := by dsimp only [τ]; rw [min_eq_right (ht.trans zero_le_one),max_eq_left ht]
      rw [hTauEq,sub_zero,abs_of_nonpos ht]
      linarith only [hlo']
    · rcases le_total (χ t) 1 with ht₁ | ht₁
      · have hTauEq : τ = χ t := by dsimp only [τ]; rw [min_eq_right ht₁,max_eq_right ht]
        rw [hTauEq,sub_self,abs_zero]
        exact hε.le
      · have hTauEq : τ = 1 := by dsimp only [τ]; rw [min_eq_left ht₁,max_eq_right zero_le_one]
        rw [hTauEq,abs_of_nonneg (sub_nonneg.mpr ht₁)]
        linarith only [hhi']
  have hAff : u s+τ*k s = (1-τ)*u s+τ*(u s+k s) := by ring
  have hBase : lo ≤ u s+τ*k s ∧ u s+τ*k s ≤ hi := by
    rw [hAff]
    have hTau' := sub_nonneg.mpr hTau₁
    refine ⟨?_,?_⟩
    · have h₁ := mul_le_mul_of_nonneg_left (hu s).1 hTau'
      have h₂ := mul_le_mul_of_nonneg_left (hu₁ s).1 hTau₀
      linarith only [h₁,h₂]
    · have h₁ := mul_le_mul_of_nonneg_left (hu s).2 hTau'
      have h₂ := mul_le_mul_of_nonneg_left (hu₁ s).2 hTau₀
      linarith only [h₁,h₂]
  have hDev : |(χ t-τ)*k s| ≤ lo/2 := by
    rw [abs_mul]
    refine (mul_le_mul hTau (k.norm_coe_le_norm s) (abs_nonneg _) hε.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (show ‖k‖ ≤ 1+‖k‖ by linarith) hε.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : 0 < 1+‖k‖).ne'
  change lo/2 ≤ u s+χ t*k s ∧ u s+χ t*k s ≤ hi+lo/2
  have hδ := abs_le.mp hDev
  constructor <;> linarith only [hBase.1,hBase.2,hδ.1,hδ.2]

end DufetelleMath.MathematicalFinance
