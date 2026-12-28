/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibrePriceAdjoint
import DufetelleMath.MathematicalFinance.CIRBoundedMultiplier

/-! Horizontal adjoint with a joint price-factor multiplier and its derivative. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)

/-- Only fibrewise first derivatives in price are needed by the adjoint. -/
def IsCIRPriceFibreMultiplier (b e : X) : Prop :=
  IsCIRBoundedMultiplier b ∧ IsCIRBoundedMultiplier e ∧
  (∀ x y, HasDerivAt (fun r => b (r,y)) (e (x,y)) x) ∧
  ∀ y, Continuous (fun x => e (x,y))

theorem IsCIRBoundedMultiplier.memLp_top {Ω : Type} [MeasurableSpace Ω] {b : Ω → ℝ}
    (hb : IsCIRBoundedMultiplier b) (μ : Measure Ω) : MemLp b ⊤ μ :=
  hb.2.elim fun M hM => memLp_top_of_bound hb.1.aestronglyMeasurable M (ae_of_all _ hM.2)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

include hν hr in
theorem cirPriceAdjointSum_multiplier (u : V) {b e f g : X} (hb : IsCIRPriceFibreMultiplier b e)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x) :
    let A := cirPriceAdjointSum j u (fun z => b z * f z) (fun z => e z * f z + b z * g z)
    Integrable A μ ∧ (∫ z, A z ∂μ) = 0 := by
  intro A
  have hc (y : ℝ) : Continuous (fun x => b (x,y)) :=
    continuous_iff_continuousAt.mpr fun x => (hb.2.2.1 x y).continuousAt
  have hm : Continuous (fun z : Z => rate*z.2/ν) := by fun_prop
  have hL := (cirPriceBandScore_lipschitz j).continuous.comp (continuous_fst (Y := ℝ))
  have h₀ : MemLp (fun z : Z => (rate*z.2/ν) * f z) 2 μ :=
    (hm.mul hf).memLp_of_hasCompactSupport cf.mul_left
  have h₁ : MemLp (fun z : Z => (rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)) 2 μ :=
    (hm.mul (hg.add (hL.mul hf))).memLp_of_hasCompactSupport (cg.add cf.mul_left).mul_left
  have h₂ : MemLp (fun z : Z => Real.sqrt (rate*z.2/ν) * f z) 2 μ :=
    ((Real.continuous_sqrt.comp hm).mul hf).memLp_of_hasCompactSupport cf.mul_left
  have h₃ : MemLp (fun z => e z * ((rate*z.2/ν)*f z)) 2 μ :=
    (hb.2.1.memLp_top μ).fun_mul h₀
  have h₄ : MemLp (fun z => b z * ((rate*z.2/ν)*(g z + cirPriceBandScore j z.1*f z))) 2 μ :=
    (hb.1.memLp_top μ).fun_mul h₁
  have h₅ : MemLp (fun z => b z * (Real.sqrt (rate*z.2/ν)*f z)) 2 μ :=
    (hb.1.memLp_top μ).fun_mul h₂
  refine cirPriceAdjointSum_fibre_integral hν hr j u _ _ ?_ ?_ ?_ ?_ ?_
  · exact fun y => (hc y).mul (hf.comp (continuous_id.prodMk continuous_const))
  · exact fun y => ((hb.2.2.2 y).mul (hf.comp (continuous_id.prodMk continuous_const))).add
      ((hc y).mul (hg.comp (continuous_id.prodMk continuous_const)))
  · exact fun x y => (hb.2.2.1 x y).mul (hd x y)
  · refine (h₃.add h₄).ae_eq (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    ring
  · exact h₅.ae_eq (ae_of_all _ fun z => mul_left_comm _ _ _)

end DufetelleMath.MathematicalFinance
