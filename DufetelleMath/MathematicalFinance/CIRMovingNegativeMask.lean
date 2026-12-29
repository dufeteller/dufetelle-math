/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRNegativePartLocality

/-! Locality of flux pairings under the negative part operation. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
variable {X Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {N : X → X} {D : X → Y → ℝ} {F G : X → Lp ℝ 2 μ}

/-- The transformation N acts on the observed quantity by the same
negative indicator as on the pivot. -/
def HasCIRNegativeMask (N : X → X) (D : X → Y → ℝ) (F : X → Lp ℝ 2 μ) : Prop :=
  ∀ x, ∀ᵐ y ∂μ, F (N x) y = (if D x y < 0 then -1 else 0)*F x y

theorem HasCIRNegativeMask.add (hf : HasCIRNegativeMask N D F)
    (hg : HasCIRNegativeMask N D G) :
    HasCIRNegativeMask N D (fun x => F x + G x) := by
  intro x
  filter_upwards [hf x,hg x,Lp.coeFn_add (F x) (G x),Lp.coeFn_add (F (N x)) (G (N x))]
    with y he hk h₀ h₁
  rw [h₁,h₀,Pi.add_apply,Pi.add_apply,he,hk,mul_add]

theorem HasCIRNegativeMask.mul (hf : HasCIRNegativeMask N D F)
    (a : Y → ℝ) (h : ∀ x, G x =ᵐ[μ] fun y => a y * F x y) :
    HasCIRNegativeMask N D G := by
  intro x
  filter_upwards [hf x,h x,h (N x)] with y he h₀ h₁
  exact h₁.trans (by rw [h₀,he,mul_left_comm])

theorem HasCIRNegativeMask.inner (hf : HasCIRNegativeMask N D F)
    (hg : HasCIRNegativeMask N D G) (x : X) :
    ⟪F x,G (N x)⟫_ℝ = -⟪F (N x),G (N x)⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hf x,hg x] with y he hk
  rw [Real.inner_apply,Real.inner_apply,he,hk]
  split <;> ring

end DufetelleMath.MathematicalFinance
