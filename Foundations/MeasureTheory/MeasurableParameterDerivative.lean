/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Measurability of derivatives in a scalar coordinate with measurable parameters. -/

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- If every scalar section is differentiable, its derivative is jointly
measurable in the parameter and the scalar argument. -/
theorem measurable_parameter_derivative
    {E : Type*} [MeasurableSpace E] (F J : E → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F)) (hJ : ∀ e z, HasDerivAt (F e) (J e z) z) :
    Measurable (Function.uncurry J) := by
  let b := fun n : ℕ => (1 : ℝ)/(n+1)
  have hb : Tendsto b atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall (fun n => by
      change b n ≠ 0
      exact (by dsimp [b]; positivity : 0 < b n).ne')
  let Q := fun (n : ℕ) (z : E × ℝ) => (F z.1 (z.2+b n)-F z.1 z.2)/b n
  have hQ (n : ℕ) : Measurable (Q n) :=
    ((hm.comp (measurable_fst.prodMk (measurable_snd.add_const (b n)))).sub hm).div_const _
  apply measurable_of_tendsto_metrizable hQ
  apply tendsto_pi_nhds.mpr
  intro z
  have hz := (hJ z.1 z.2).tendsto_slope_zero.comp hb
  simpa only [Q,Function.uncurry,Function.comp_def,div_eq_mul_inv,smul_eq_mul,mul_comm] using hz

/-- The derivative in a fixed direction of a jointly measurable,
pointwise differentiable family is jointly measurable. -/
theorem measurable_parameter_fderiv_apply
    {E X : Type*} [MeasurableSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (F : E → X → ℝ) (hm : Measurable (Function.uncurry F))
    (hD : ∀ e, Differentiable ℝ (F e)) (v : X) :
    Measurable (fun z : E × X => fderiv ℝ (F z.1) z.2 v) := by
  let map : (E × X) × ℝ → E × X := fun z => (z.1.1,z.1.2+z.2 • v)
  have hMap : Measurable map := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add (measurable_snd.smul measurable_const))
  let line := fun (z : E × X) (t : ℝ) => F z.1 (z.2+t • v)
  let jet := fun (z : E × X) (t : ℝ) => fderiv ℝ (F z.1) (z.2+t • v) v
  have hDiff (z : E × X) (t : ℝ) : HasDerivAt (line z) (jet z t) t := by
    have he : HasDerivAt (fun s : ℝ => z.2+s • v) v t := by
      change HasDerivAt ((fun _ : ℝ => z.2)+fun s => s • v) v t
      simpa only [id_eq,one_smul,zero_add] using
        (hasDerivAt_const t z.2).add ((hasDerivAt_id t).smul_const v)
    exact ((hD z.1 (z.2+t • v)).hasFDerivAt.comp_hasDerivAt t he)
  have hMeas := measurable_parameter_derivative line jet (hm.comp hMap) hDiff
  have hAt := hMeas.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : E × X => (0 : ℝ))))
  simpa only [Function.comp_def,Function.uncurry,jet,id_eq,zero_smul,add_zero] using hAt

end DufetelleMath.MeasureTheory
