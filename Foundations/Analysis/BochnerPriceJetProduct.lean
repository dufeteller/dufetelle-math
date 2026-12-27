/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.JointFibreRepresentative
import Foundations.Analysis.WeakVectorPriceJetProductTests

/-! Joint versions and weak identities for products of nested Bochner price jets. -/

open Filter MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ μ : Measure ℝ}

local notation "U" => (Lp (Lp ℝ 2 μ) 2 τ : Type)
local notation "V" => (Lp (Lp E 2 μ) 2 τ : Type _)

/-- Time slices of the order-k Leibniz expression computed using the two Bochner classes. -/
noncomputable def bochnerPriceJetProduct (u : ℕ → U) (v : ℕ → V) (k : ℕ) (t x : ℝ) : E :=
  vectorPriceJetProduct (fun d y => u d t y) (fun d y => v d t y) k x

/-- Each finite Leibniz expression has one jointly measurable representative. No
pointwise time continuity is required of its highest square-integrable coordinates. -/
theorem exists_joint_bochnerPriceJetProduct [CompleteSpace E] (u : ℕ → U) (v : ℕ → V)
    (k : ℕ) :
    ∃ f : ℝ × ℝ → E, StronglyMeasurable f ∧
      ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[μ] bochnerPriceJetProduct u v k t := by
  choose F hF eF using fun d => DufetelleMath.MeasureTheory.exists_jointFibreRepresentative (u d)
  choose G hG eG using fun d => DufetelleMath.MeasureTheory.exists_jointFibreRepresentative (v d)
  let f (z : ℝ × ℝ) := ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) • (F d z • G (k-d) z)
  refine ⟨f,?_,?_⟩
  · exact Finset.stronglyMeasurable_fun_sum _ fun d _ =>
      stronglyMeasurable_const.smul ((hF d).smul (hG (k-d)))
  · filter_upwards [ae_all_iff.mpr eF,ae_all_iff.mpr eG] with t ht ht'
    filter_upwards [ae_all_iff.mpr ht,ae_all_iff.mpr ht'] with x hx hx'
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg₂ (fun a b => (k.choose d : ℝ) • (a • b)) (hx d) (hx' (k-d))

/-- The two weak derivative identities pass through the Leibniz sum on any
full-measure set of times where the input tests hold. -/
theorem bochnerPriceJetProduct_weakTest {n : ℕ} (u : ℕ → U) (v : ℕ → V)
    (L : E →L[ℝ] ℝ) (t : ℝ)
    (hu : ∀ d ≤ n, LocallyIntegrable (u d t) volume)
    (hv : ∀ d ≤ n, LocallyIntegrable (fun x => L (v d t x)) volume)
    (hDu : ∀ d < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) t x*φ x) = -(∫ x, u d t x*deriv φ x))
    (hDv : ∀ d < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, L (v (d+1) t x)*φ x) = -(∫ x, L (v d t x)*deriv φ x))
    (w : ℕ → V) (hw : ∀ d ≤ n, bochnerPriceJetProduct u v d t =ᵐ[volume] w d t)
    {k : ℕ} (hk : k < n)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, L (w (k+1) t x)*φ x) = -(∫ x, L (w k t x)*deriv φ x) := by
  have he (d : ℕ) (hd : d ≤ n) (ψ : ℝ → ℝ) :
      (∫ x, L (w d t x)*ψ x) = ∫ x, L (bochnerPriceJetProduct u v d t x)*ψ x :=
    integral_congr_ae ((hw d hd).mono fun x hx => congrArg (fun y => L y * ψ x) hx.symm)
  rw [he _ hk φ, he _ hk.le (deriv φ)]
  exact vectorPriceJetProduct_weakTest hk L (fun d y => u d t y) (fun d y => v d t y)
    hu hv hDu hDv φ hφ hφC

end DufetelleMath.Analysis
