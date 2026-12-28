/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorAdjointSums

/-! Horizontal adjoint for probes continuous on each price fibre. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open private continuous_cirPriceAdjoint_pair integral_cirPriceAdjoint_prod
  integral_cirPriceAdjoint_slice from DufetelleMath.MathematicalFinance.CIRClosedPriceAdjoint

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Z" => (ℝ × ℝ)

include hν hr in
/-- Freezing the factor in each price probe avoids a boundary regularity
assumption on the joint perturbation or its horizontal derivative. -/
theorem cirPriceAdjointSum_fibre_integral (u : V) (f g : Z → ℝ)
    (hf : ∀ y, Continuous (fun x => f (x,y)))
    (hg : ∀ y, Continuous (fun x => g (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x)
    (hp : MemLp (fun z : Z => (rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)) 2 μ)
    (hq : MemLp (fun z : Z => Real.sqrt (rate*z.2/ν) * f z) 2 μ) :
    Integrable (cirPriceAdjointSum j u f g) μ ∧ (∫ z, cirPriceAdjointSum j u f g z ∂μ) = 0 := by
  have hi := (Lp.memLp (S[0] u)).integrable_mul hp
  have hj := (Lp.memLp (S[1] u)).integrable_mul hq
  refine ⟨hi.add hj,(integral_add hi hj).trans (eq_neg_iff_add_eq_zero.mp ?_)⟩
  let p (z : ℝ × ℝ) := (rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)
  let q (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν) * f z
  have hc := isClosed_eq (continuous_cirPriceAdjoint_pair j 0 hp) (continuous_cirPriceAdjoint_pair j 1 hq).neg
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u hc ?_
  intro v
  let U := cirInteriorTestOnGraph ν rate μ v
  let X (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν) * fderiv ℝ v.val z (1,0)
  have h₀ : S[0] U =ᵐ[μ] v.val := cirClosedEnergyGraph_component_on_test ν rate μ 0 v
  have h₁ : S[1] U =ᵐ[μ] X := cirClosedEnergyGraph_component_on_test ν rate μ 1 v
  change (∫ z, S[0] U z * p z ∂μ) = -(∫ z, S[1] U z * q z ∂μ)
  rw [integral_congr_ae (h₀.mono fun z hz => congrArg (· * p z) hz),
    integral_congr_ae (h₁.mono fun z hz => congrArg (· * q z) hz)]
  exact integral_cirPriceAdjoint_prod hν hr j (fun z => v.val z * p z) (fun z => X z * q z)
    (((Lp.memLp _).ae_eq h₀).integrable_mul hp) (((Lp.memLp _).ae_eq h₁).integrable_mul hq)
    (fun y hy => integral_cirPriceAdjoint_slice j v (fun z => f (z.1,y)) (fun z => g (z.1,y))
      ((hf y).comp continuous_fst) ((hg y).comp continuous_fst) (fun x _ => hd x y) y
      (rate*y/ν) (div_nonneg (mul_nonneg hr.le hy) (zero_lt_one.trans hν).le))

end DufetelleMath.MathematicalFinance
