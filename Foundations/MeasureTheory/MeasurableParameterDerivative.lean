import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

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

end DufetelleMath.MeasureTheory
