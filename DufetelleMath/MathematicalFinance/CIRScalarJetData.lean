/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenJetFamily

/-! Passing from scalar price traces to a pair of relative fields on an interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} [MeasurableSpace I]

/-- A measurable change of time can select any fixing interval. The
constant here is independent of the interval and its starting point. -/
theorem isCIRFrozenJetData_of_scalar (μ : Measure Z)
    (f g : E → I × ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x, Measurable (f x)) (hd : ∀ x, Measurable (g x))
    (hb : ∀ x t z, |f x (t,z)| ≤ C*‖x‖ ∧ |g x (t,z)| ≤ C*‖x‖)
    (ha : ∀ t, ∃ A D : E →L[ℝ] Lp ℝ ⊤ μ, ∀ x, ∀ᵐ z ∂μ,
      A x z = f x (t,z.1) ∧ D x z = g x (t,z.1))
    {θ : ℝ → I} (hθ : Measurable θ) :
    IsCIRFrozenJetData μ
      (fun x : E × E => fun r => f x.1 (θ r.1,r.2.1))
      (fun x => fun r => g x.1 (θ r.1,r.2.1))
      (fun x => fun r => f x.2 (θ r.1,r.2.1)) C := by
  refine ⟨hC,?_,?_,?_⟩
  · have hp : Measurable (fun r : ℝ × Z => (θ r.1,r.2.1)) :=
      (hθ.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    exact fun x => ⟨(hm x.1).comp hp,(hd x.1).comp hp,(hm x.2).comp hp⟩
  · intro x r
    have h₁ := hb x.1 (θ r.1) r.2.1
    have h₂ := hb x.2 (θ r.1) r.2.1
    have hfst := mul_le_mul_of_nonneg_left (norm_fst_le x) hC
    exact ⟨h₁.1.trans hfst,h₁.2.trans hfst,
      h₂.1.trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hC)⟩
  intro t
  obtain ⟨A,D,h⟩ := ha (θ t)
  let U := ContinuousLinearMap.fst ℝ E E
  let V := ContinuousLinearMap.snd ℝ E E
  refine ⟨A.comp U,D.comp U,A.comp V,fun x => ?_⟩
  exact ((h x.1).and (h x.2)).mono fun z hz => ⟨hz.1.1,hz.1.2,hz.2.1⟩

end DufetelleMath.MathematicalFinance
