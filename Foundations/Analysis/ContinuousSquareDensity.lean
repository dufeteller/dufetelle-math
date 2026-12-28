/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Foundations.Analysis.PointwiseContinuousScalarLpProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuous square-integrable densities of perturbed measures. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

section

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]

local notation "A" => BoundedContinuousFunction X ℝ
local notation "E" => (Lp ℝ 2 μ : Type _)

/-- A single continuous density in a fixed pivot realizes all the measures. -/
def HasContinuousSquareDensity (μ : Measure X) (m : S → Measure X) : Prop :=
  ∃ w : C(S,Lp ℝ 2 μ), ∀ t,
    (∀ᵐ x ∂μ, 0 ≤ w t x) ∧ m t = μ.withDensity (ENNReal.ofReal ∘ w t)

/-- Multiplication by the reference ratio needs pointwise time
continuity and a uniform bound. The perturbation is continuous in norm. -/
theorem hasContinuousSquareDensity_of_relative [IsFiniteMeasure μ]
    (a : S → X → ℝ) (ha : ∀ t, Continuous (a t)) (hc : ∀ x, Continuous (fun t => a t x))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t x, ‖a t x‖ ≤ B) (hp : ∀ t x, 0 ≤ a t x)
    (u : C(S,E)) (hu : ∀ t, ∀ᵐ x ∂μ, 0 ≤ 1 + u t x) :
    HasContinuousSquareDensity μ (fun t =>
      (μ.withDensity (ENNReal.ofReal ∘ a t)).withDensity (fun x => ENNReal.ofReal (1 + u t x))) := by
  let b : S → A := fun t => BoundedContinuousFunction.ofNormedAddCommGroup (a t) (ha t) B (hb t)
  have hbn (t : S) : ‖b t‖ ≤ B := (BoundedContinuousFunction.norm_le hB).mpr (hb t)
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  let e := h1.toLp (fun _ => (1 : ℝ))
  let w (t : S) := boundedContinuousScalarLpProduct (b t) (e + u t)
  have hw : Continuous w :=
    (continuous_pointwiseScalarLpProduct (μ := μ) b hbn hc).comp
      (continuous_id.prodMk (continuous_const.add u.continuous))
  refine ⟨⟨w,hw⟩,?_⟩
  intro t
  have he : ∀ᵐ x ∂μ, w t x = a t x * (1 + u t x) := by
    filter_upwards [boundedContinuousScalarLpProduct_ae (b t) (e + u t),
      Lp.coeFn_add e (u t),h1.coeFn_toLp] with x h₀ h₂ h₃
    exact h₀.trans (congrArg (a t x * ·) (h₂.trans (congrArg (· + u t x) h₃)))
  refine ⟨(he.and (hu t)).mono fun x h => h.1.symm ▸ mul_nonneg (hp t x) h.2,?_⟩
  have hd := (ha t).measurable.ennreal_ofReal
  have hm := (measurable_const (a := (1 : ℝ))).add (Lp.stronglyMeasurable (u t)).measurable
  refine (withDensity_mul μ hd hm.ennreal_ofReal).symm.trans (withDensity_congr_ae ?_)
  refine he.mono fun x hx => ?_
  exact (ENNReal.ofReal_mul (hp t x)).symm.trans (congrArg ENNReal.ofReal hx.symm)

end

variable {X S : Type*} [MeasurableSpace X] [TopologicalSpace S] {μ : Measure X}

/-- Integrals against every square-integrable observable vary continuously.
In particular the test need not be continuous in the space variable. -/
theorem HasContinuousSquareDensity.integral {m : S → Measure X}
    (h : HasContinuousSquareDensity μ m) {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∀ t, Integrable f (m t)) ∧ Continuous (fun t => ∫ x, f x ∂m t) := by
  obtain ⟨w,hw⟩ := h
  let v := hf.toLp f
  have aux (t : S) : Integrable f (m t) ∧ (∫ x, f x ∂m t) = ⟪v,w t⟫_ℝ := by
    have hm : Measurable (ENNReal.ofReal ∘ w t) :=
      (Lp.stronglyMeasurable (w t)).measurable.ennreal_ofReal
    have hfin : ∀ᵐ x ∂μ, (ENNReal.ofReal ∘ w t) x < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have he : (fun x => ((ENNReal.ofReal ∘ w t) x).toReal • f x) =ᵐ[μ]
        fun x => ⟪v x,w t x⟫_ℝ := by
      filter_upwards [(hw t).1,hf.coeFn_toLp] with x hx hv
      exact (congrArg (· • f x) (ENNReal.toReal_ofReal hx)).trans
        (by change w t x * f x = ⟪v x,w t x⟫_ℝ
            rw [Real.inner_apply]
            exact (congrArg (w t x * ·) hv.symm).trans (mul_comm _ _))
    rw [(hw t).2]
    exact ⟨(integrable_withDensity_iff_integrable_smul' hm hfin).mpr
      ((L2.integrable_inner v (w t)).congr he.symm),
      (integral_withDensity_eq_integral_toReal_smul hm hfin f).trans
        ((integral_congr_ae he).trans (L2.inner_def v (w t)).symm)⟩
  refine ⟨fun t => (aux t).1,?_⟩
  exact (show Continuous (fun t => ⟪v,w t⟫_ℝ) from continuous_const.inner w.continuous).congr
    (fun t => (aux t).2.symm)

/-- Setwise continuity on a finite base measure. -/
theorem HasContinuousSquareDensity.measure [IsFiniteMeasure μ] {m : S → Measure X}
    (h : HasContinuousSquareDensity μ m) (s : Set X) (hs : MeasurableSet s) :
    Continuous (fun t => (m t s).toReal) := by
  have hf : MemLp (s.indicator (fun _ => (1 : ℝ))) 2 μ := (memLp_const 1).indicator hs
  refine (h.integral hf).2.congr fun t => ?_
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  rfl

/-- Narrow continuity of the resulting probability curve. -/
theorem HasContinuousSquareDensity.probability [TopologicalSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] {m : S → Measure X}
    (h : HasContinuousSquareDensity μ m) (hm : ∀ t, IsProbabilityMeasure (m t)) :
    Continuous (Y := ProbabilityMeasure X) (fun t => ⟨m t,hm t⟩) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f => ?_
  have hf : MemLp f 2 μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)
  exact (h.integral hf).2

end DufetelleMath.Analysis
