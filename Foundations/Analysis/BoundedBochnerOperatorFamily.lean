/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOperatorFamily

/-! Bounded measurable operator classes act continuously on Bochner spaces. -/

open Filter MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
/-- The norm of a bounded Bochner class is an essential bound for its values. -/
theorem ae_norm_le_boundedBochnerClass (u : Lp X ⊤ μ) : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  have h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖u‖ₑ := by
    rw [Lp.enorm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact ae_le_eLpNormEssSup
  exact h.mono fun _ hx => by
    rw [← toReal_enorm,← toReal_enorm]
    exact ENNReal.toReal_mono (by simp) hx

/-- The Bochner lift of a bounded measurable field of operators depends
linearly and continuously on the operator class in the essential norm. -/
noncomputable def lpTopOperatorFamily (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (X →L[ℝ] Y) ⊤ μ →L[ℝ] Lp X p μ →L[ℝ] Lp Y p μ := by
  let M (a : Lp (X →L[ℝ] Y) ⊤ μ) : Lp X p μ →L[ℝ] Lp Y p μ :=
    lpOperatorFamily a (Lp.aestronglyMeasurable a) ‖a‖₊ (ae_norm_le_boundedBochnerClass a)
  have hM (a : Lp (X →L[ℝ] Y) ⊤ μ) (u : Lp X p μ) : M a u =ᵐ[μ] fun x => a x (u x) :=
    lpOperatorFamily_coe a (Lp.aestronglyMeasurable a) ‖a‖₊ (ae_norm_le_boundedBochnerClass a) u
  let L : Lp (X →L[ℝ] Y) ⊤ μ →ₗ[ℝ] Lp X p μ →L[ℝ] Lp Y p μ :=
    { toFun := M
      map_add' a b := by
        ext u : 1
        apply Lp.ext
        filter_upwards [hM (a+b) u,hM a u,hM b u,Lp.coeFn_add a b,
          Lp.coeFn_add (M a u) (M b u)] with x hab ha hb h₀ h₁
        change M (a+b) u x = (M a u+M b u) x
        rw [hab,h₀,h₁,Pi.add_apply,Pi.add_apply,ha,hb,add_apply]
      map_smul' c a := by
        ext u : 1
        apply Lp.ext
        filter_upwards [hM (c • a) u,hM a u,Lp.coeFn_smul c a,
          Lp.coeFn_smul c (M a u)] with x hca ha h₀ h₁
        change M (c • a) u x = (c • M a u) x
        rw [hca,h₀,h₁,Pi.smul_apply,Pi.smul_apply,ha,smul_apply] }
  refine L.mkContinuous 1 fun a => ?_
  change ‖M a‖ ≤ 1*‖a‖
  rw [one_mul]
  unfold M lpOperatorFamily
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Evaluating the lifted operator class agrees with pointwise evaluation. -/
theorem lpTopOperatorFamily_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp (X →L[ℝ] Y) ⊤ μ) (u : Lp X p μ) :
    lpTopOperatorFamily μ p a u =ᵐ[μ] fun x => a x (u x) :=
  lpOperatorFamily_coe a (Lp.aestronglyMeasurable a) ‖a‖₊ (ae_norm_le_boundedBochnerClass a) u

/-- Any essentially bounded representative acts by its associated operator
class, independently of the bound used to lift the representative. -/
theorem lpTopOperatorFamily_eq_of_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : Lp (X →L[ℝ] Y) ⊤ μ)
    (A : α → X →L[ℝ] Y) (hA : AEStronglyMeasurable A μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (he : a =ᵐ[μ] A) :
    lpTopOperatorFamily μ p a = lpOperatorFamily A hA C hC := by
  ext u : 1
  apply Lp.ext
  filter_upwards [lpTopOperatorFamily_ae a u,lpOperatorFamily_coe A hA C hC u,he] with x ha hA hx
  rw [ha,hA,hx]

end DufetelleMath.Analysis
