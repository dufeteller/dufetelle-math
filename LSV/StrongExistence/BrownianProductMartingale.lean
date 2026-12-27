/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.FiniteHorizonBrownianMartingales
import Mathlib.MeasureTheory.Integral.Prod

/-! A pair with independent Gaussian vector increments has zero mixed
compensator in the filtration from which its increments are independent. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

namespace LSV

/-- The Brownian product is a martingale when each joint increment is
independent of the entire past and has the Gaussian product law. -/
theorem brownian_product_martingale_of_vector_increments
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {hT : 0 ≤ T} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (B U : Icc (0 : ℝ) T → Ω → ℝ)
    (hB : FiniteHorizonBrownian T hT μ ℱ B) (hU : FiniteHorizonBrownian T hT μ ℱ U)
    (hjoint : ∀ (s t : Icc (0 : ℝ) T) (hst : s ≤ t),
      let X := fun ω => (B t ω - B s ω, U t ω - U s ω)
      let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
        HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) :
    Martingale (fun t ω => B t ω * U t ω) ℱ μ := by
  apply martingale_of_increment_condExp_zero μ ℱ _
    (fun t => (hB.stronglyAdapted t).mul (hU.stronglyAdapted t))
    (fun t => (hB.memLp_two t).integrable_mul (hU.memLp_two t))
  intro s t hst
  let X := fun ω => B t ω - B s ω
  let Y := fun ω => U t ω - U s ω
  let Z := fun ω => (X ω, Y ω)
  let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
  have hX2 : MemLp X 2 μ := (hB.memLp_two t).sub (hB.memLp_two s)
  have hY2 : MemLp Y 2 μ := (hU.memLp_two t).sub (hU.memLp_two s)
  have hXi := hX2.integrable (by norm_num)
  have hYi := hY2.integrable (by norm_num)
  have hZm : Measurable Z :=
    ((((hB.stronglyAdapted t).mono (ℱ.le t)).measurable).sub
      (((hB.stronglyAdapted s).mono (ℱ.le s)).measurable)).prodMk
    ((((hU.stronglyAdapted t).mono (ℱ.le t)).measurable).sub
      (((hU.stronglyAdapted s).mono (ℱ.le s)).measurable))
  have hZi : Integrable (fun ω => X ω * Y ω) μ := hX2.integrable_mul hY2
  have hiz : (∫ ω, X ω * Y ω ∂μ) = 0 := by
    have hh : HasLaw Z ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ := (hjoint s t hst).2
    have hm : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := measurable_fst.mul measurable_snd
    have he := hh.integral_comp hm.aestronglyMeasurable
    change (∫ ω, X ω * Y ω ∂μ) = ∫ z : ℝ × ℝ, z.1 * z.2 ∂((gaussianReal 0 v).prod
      (gaussianReal 0 v)) at he
    rw [he]
    change (∫ z : ℝ × ℝ, id z.1 * id z.2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v))) = 0
    rw [integral_prod_mul id id]
    change (∫ x : ℝ, x ∂gaussianReal 0 v) * (∫ y : ℝ, y ∂gaussianReal 0 v) = 0
    rw [integral_id_gaussianReal, zero_mul]
  have hZe : condExp (ℱ s) μ (fun ω => X ω * Y ω) =ᵐ[μ] 0 := by
    have hm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        (fun ω => X ω * Y ω) := by
      exact ((measurable_fst.mul measurable_snd).comp (comap_measurable Z)).stronglyMeasurable
    have hh := condExp_indep_eq hZm.comap_le (ℱ.le s) hm (hjoint s t hst).1.symm
    change _ =ᵐ[μ] (fun _ => 0)
    simpa only [hiz] using hh
  have hBi : Integrable (fun ω => B s ω * Y ω) μ := (hB.memLp_two s).integrable_mul hY2
  have hUi : Integrable (fun ω => U s ω * X ω) μ := (hU.memLp_two s).integrable_mul hX2
  have hBe : condExp (ℱ s) μ (fun ω => B s ω * Y ω) =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (hB.stronglyAdapted s) hBi hYi, hU.increment_condExp_zero s t hst] with ω hl hr
    change condExp (ℱ s) μ (fun ω => B s ω * Y ω) ω = B s ω * condExp (ℱ s) μ Y ω at hl
    change condExp (ℱ s) μ Y ω = 0 at hr
    rw [hl, hr, mul_zero, Pi.zero_apply]
  have hUe : condExp (ℱ s) μ (fun ω => U s ω * X ω) =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (hU.stronglyAdapted s) hUi hXi, hB.increment_condExp_zero s t hst] with ω hl hr
    change condExp (ℱ s) μ (fun ω => U s ω * X ω) ω = U s ω * condExp (ℱ s) μ X ω at hl
    change condExp (ℱ s) μ X ω = 0 at hr
    rw [hl, hr, mul_zero, Pi.zero_apply]
  have he : (fun ω => B t ω * U t ω - B s ω * U s ω) =
      fun ω => B s ω * Y ω + U s ω * X ω + X ω * Y ω := by
    funext ω
    dsimp only [X, Y]
    ring
  change condExp (ℱ s) μ (fun ω => B t ω * U t ω - B s ω * U s ω) =ᵐ[μ] 0
  rw [he]
  have hBUs := (condExp_add hBi hUi (m := ℱ s)).trans (hBe.add hUe)
  have hh := (condExp_add (hBi.add hUi) hZi (m := ℱ s)).trans (hBUs.add hZe)
  change condExp (ℱ s) μ (fun ω => B s ω * Y ω + U s ω * X ω + X ω * Y ω) =ᵐ[μ] _ at hh
  simpa only [add_zero] using hh

end LSV
