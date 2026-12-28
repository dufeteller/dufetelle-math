/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedMeasurableFields

/-! Pullback of a pointwise bounded field along a measurable observation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
local notation "F" => (boundedMeasurableFields Ω : Type)

/-- No relation between a reference measure on the field domain and the
observed law is necessary. Values are retained at every point until the
observation takes place. -/
theorem exists_boundedFieldObservation (μ : Measure Z) (θ : Z → Ω) (hθ : Measurable θ) :
    ∃ L : F →L[ℝ] Lp ℝ ⊤ μ, ∀ f, ‖L f‖ ≤ ‖f‖ ∧
      ∀ᵐ z ∂μ, L f z = boundedFieldValue f (θ z) := by
  let a := fun f : F => boundedFieldValue f ∘ θ
  have hb (f : F) : ∀ᵐ z ∂μ, ‖a f z‖ ≤ ‖f‖ :=
    Eventually.of_forall fun z => norm_boundedFieldValue_le f (θ z)
  have hm (f : F) : MemLp (a f) ⊤ μ :=
    memLp_top_of_bound ((boundedFieldValue_measurable f).comp hθ).aestronglyMeasurable ‖f‖ (hb f)
  let g (f : F) := (hm f).toLp (a f)
  let d : F →ₗ[ℝ] Lp ℝ ⊤ μ :=
    { toFun := g
      map_add' := by
        intro f k
        apply Lp.ext
        filter_upwards [(hm (f+k)).coeFn_toLp, (hm f).coeFn_toLp, (hm k).coeFn_toLp,
          Lp.coeFn_add (g f) (g k)] with z hz hf hk he
        exact hz.trans ((congrArg₂ (· + ·) hf.symm hk.symm).trans he.symm)
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [(hm (r • f)).coeFn_toLp, (hm f).coeFn_toLp,
          Lp.coeFn_smul r (g f)] with z hz hf he
        exact hz.trans ((congrArg (r • ·) hf.symm).trans he.symm) }
  have hn (f : F) : ‖d f‖ ≤ ‖f‖ := by
    change ‖(hm f).toLp (a f)‖ ≤ ‖f‖
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hm f).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (eLpNormEssSup_le_of_ae_bound (hb f))
  exact ⟨d.mkContinuous 1 (fun f => (hn f).trans_eq (one_mul _).symm),
    fun f => ⟨hn f,(hm f).coeFn_toLp⟩⟩

end DufetelleMath.Analysis
