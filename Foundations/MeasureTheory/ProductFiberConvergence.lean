/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-! Transfer of convergence in measure to almost every product fiber. -/

open Filter MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A joint limit in measure agrees with the separate limits in measure
on almost every fiber. The fiberwise limit need only be specified up
to null sets on its own sample space. -/
theorem ae_eq_fiber_limits_of_tendstoInMeasure
    {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E]
    (ν : Measure A) [SFinite ν] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : ℕ → E → A × Ω → ℝ) (J : E → A × Ω → ℝ) (K : A → E → Ω → ℝ)
    (hm : ∀ n e, Measurable (Q n e))
    (hJoint : ∀ e, TendstoInMeasure (ν.prod μ) (fun n => Q n e) atTop (J e))
    (hFiber : ∀ a e, TendstoInMeasure μ (fun n ω => Q n e (a,ω)) atTop (K a e)) :
    ∀ᵐ a ∂ν, ∀ e, (fun ω => J e (a,ω)) =ᵐ[μ] K a e := by
  apply ae_all_iff.mpr
  intro e
  obtain ⟨s,hs,hAe⟩ := (hJoint e).exists_seq_tendsto_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hAe] with a ha
  have hSub : TendstoInMeasure μ (fun n ω => Q (s n) e (a,ω)) atTop (fun ω => J e (a,ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hm (s n) e).comp measurable_prodMk_left).aestronglyMeasurable) ha
  exact tendstoInMeasure_ae_unique hSub ((hFiber a e).comp hs.tendsto_atTop)

end DufetelleMath.MeasureTheory
