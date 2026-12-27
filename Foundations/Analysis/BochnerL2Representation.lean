/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Pathwise representatives of Bochner integrals valued in real L². -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace DufetelleMath.Analysis

/-- When an integrable field of L² classes has a jointly integrable
representative, the Bochner integral is represented by its pathwise
integral almost everywhere. -/
theorem integral_L2_ae_eq_pathwise {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {ν : Measure T} [SFinite ν] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : T → Lp ℝ 2 μ) (hc : Integrable c ν)
    (f : T × Ω → ℝ) (hf : Integrable f (ν.prod μ))
    (hrep : ∀ᵐ t ∂ν, (c t : Ω → ℝ) =ᵐ[μ] fun x => f (t,x)) :
    (fun x => (∫ t, c t ∂ν) x) =ᵐ[μ] fun x => ∫ t, f (t,x) ∂ν := by
  have hi := (Lp.memLp (∫ t, c t ∂ν)).integrable one_le_two
  have hj := hf.integral_prod_right
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hi.integrableOn)
    (fun _ _ _ => hj.integrableOn) ?_
  intro s hs hsm
  let E : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hs hsm.ne (1 : ℝ))
  have hE (g : Lp ℝ 2 μ) : E g = ∫ x in s, g x ∂μ := L2.inner_indicatorConstLp_one hs hsm.ne g
  have hL := (E.integral_comp_comm hc).symm
  simp_rw [hE] at hL
  refine hL.trans ?_
  have hR : Integrable f (ν.prod (μ.restrict s)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_prod_symm f hR, integral_prod f hR]
  apply integral_congr_ae
  filter_upwards [hrep] with t ht
  exact integral_congr_ae (ae_restrict_of_ae ht)

end DufetelleMath.Analysis
