/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarStoppedExpectedTestBound
import LSV.StrongExistence.ScalarLocalItoExpected

/-! A Lyapunov expectation bound from the bounded stopped Itô data. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LSV

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

local notation "Θ" => Icc (0 : ℝ) d.T
local notation "ν" => μ.prod (volume.restrict (Ioc 0 d.T))

/-- The expected stopped generator test and its growth majorant give the
discounted expectation estimate used for Lyapunov exit tests. -/
theorem OriginalLSVCoefficientValues.scalar_stopped_ito_lyapunov_bound
    (X : Ω → C(Θ,ℝ)) (hX : Measurable X) (τ : Ω → Θ) (hτ : Measurable τ)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
        |σ (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ A ∧
        |b (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ B)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (P : BoundedScalarItoData μ ℱ R L)
    (hState : P.state = fun t ξ => X ξ (min t (τ ξ)))
    (hFields : ∀ᵐ w : Ω × ℝ ∂ν,
      P.diff w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => σ (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1 ∧
      P.drift w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => b (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφN : ∀ x, 0 ≤ φ x)
    (C : ℝ) (hC : 0 ≤ C)
    (hGen : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      let x := X w.1 (scalarTimeClamp d.T hT.le w.2)
      σ (w.2,x)^2/2*deriv (deriv φ) x + b (w.2,x)*deriv φ x ≤ C*φ x)
    (t : Θ) :
    (∫ ξ, Real.exp (-C*t.val)*φ (X ξ (min t (τ ξ))) ∂μ) ≤
      ∫ ξ, φ (X ξ ⟨0,le_rfl,hT.le⟩) ∂μ := by
  let G (z : ℝ × ℝ) := σ z^2/2*deriv (deriv φ) z.2+b z*deriv φ z.2
  obtain ⟨M,hM⟩ := hφC.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₁,hM₁⟩ := hφC.deriv.exists_bound_of_continuous (hφ.continuous_deriv (by norm_num))
  have hDeriv₁ := (contDiff_infty_iff_deriv.mp hφ).2
  obtain ⟨M₂,hM₂⟩ := hφC.deriv.deriv.exists_bound_of_continuous (hDeriv₁.continuous_deriv (by norm_num))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hG : Measurable G :=
    (((hσ.pow_const 2).div_const 2).mul
      ((hDeriv₁.continuous_deriv (by norm_num)).measurable.comp measurable_snd)).add
        (hb.mul ((hφ.continuous_deriv (by norm_num)).measurable.comp measurable_snd))
  let F (w : Ω × ℝ) := (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2))
  have hF : Measurable F := measurable_snd.prodMk
    (continuous_eval.measurable.comp ((hX.comp measurable_fst).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_snd)))
  have hStop : MeasurableSet {w : Ω × ℝ | w.2 ≤ (τ w.1).val} :=
    measurableSet_le measurable_snd (measurable_subtype_coe.comp (hτ.comp measurable_fst))
  have hBound : Integrable (fun w : Ω × ℝ => if w.2 ≤ (τ w.1).val then G (F w) else 0) ν := by
    let K := A^2/2*M₂+B*M₁
    have hK : 0 ≤ K := add_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans (hM₂ 0)))
      (mul_nonneg hB ((norm_nonneg _).trans (hM₁ 0)))
    refine (integrable_const K).mono' ((hG.comp hF).ite hStop measurable_const).aestronglyMeasurable ?_
    filter_upwards [h] with w hw
    by_cases hwStop : w.2 ≤ (τ w.1).val
    · have hσA := (hw hwStop).1
      have hbB := (hw hwStop).2
      rw [ite_eq_left hwStop]
      change ‖σ (F w)^2/2*deriv (deriv φ) (F w).2+b (F w)*deriv φ (F w).2‖ ≤ K
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ σ (F w)^2/2)]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hσA 2) (by norm_num))
          (hM₂ _) (norm_nonneg _) (by positivity)
      · rw [norm_mul, Real.norm_eq_abs (b (F w))]
        exact mul_le_mul hbB (hM₁ _) (norm_nonneg _) hB
    · simpa only [ite_eq_right hwStop, norm_zero] using hK
  have hTest (t : Θ) : HasScalarExpectedStoppedTest hT.le μ X τ φ G t :=
    d.scalar_expected_ito_stop (hT := hT) X τ σ b A B hA hB h R L hR hL P hState hFields φ hφ hφC t
  have hPath : ∀ᵐ ξ ∂μ, ∀ t : Θ, 0 ≤ φ (X ξ (min t (τ ξ))) ∧ φ (X ξ (min t (τ ξ))) ≤ M :=
    ae_of_all _ fun ξ t => ⟨hφN _, (Real.norm_of_nonneg (hφN _)).symm.trans_le (hM _)⟩
  have hGr := scalarExpectedStoppedTest_le_exp hT.le X hX τ hτ φ hφ.continuous.measurable
    G C M hC hM₀ hPath hBound hGen hTest t
  exact (integral_const_mul _ _).trans_le
    ((mul_le_mul_of_nonneg_left hGr (Real.exp_nonneg _)).trans_eq (by
      rw [mul_left_comm,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]))

end LSV
