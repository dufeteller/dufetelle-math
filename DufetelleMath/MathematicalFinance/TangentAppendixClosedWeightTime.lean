/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedSourceTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time differentiation of the inverse fibre density in the supremum norm. -/

open Filter MeasureTheory Set LSV LSV.CommonMarginal
open scoped Topology

namespace DufetelleMath.MathematicalFinance

private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

private theorem hasDerivAt_continuousMap_of_eval {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w dw : ℝ → C(X, ℝ)) (cdw : Continuous dw) {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (h : ∀ r ∈ Ioo 0 T, ∀ z, HasDerivAt (fun v => w v z) (dw r z) r) :
    HasDerivAt w (dw t) t := by
  let G (r : ℝ) := w t + ∫ s in t..r, dw s
  have dG : HasDerivAt G (dw t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cdw.intervalIntegrable t t)
      cdw.aestronglyMeasurable.stronglyMeasurableAtFilter cdw.continuousAt).const_add (w t)
  have he : G =ᶠ[𝓝 t] w := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    ext z
    have slope : ∀ v ∈ uIcc t r, HasDerivAt (fun x => w x z) (dw v z) v :=
      fun v hv => h v (ordConnected_Ioo.uIcc_subset ht hr hv) z
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt slope
      (((ContinuousMap.evalCLM ℝ z).continuous.comp cdw).intervalIntegrable t r)
    change w t z + (ContinuousMap.evalCLM ℝ z) (∫ s in t..r, dw s) = w r z
    rw [← (ContinuousMap.evalCLM ℝ z).intervalIntegral_comp_comm (cdw.intervalIntegrable t r)]
    change w t z + (∫ s in t..r, dw s z) = w r z
    rw [eq]
    ring
  exact dG.congr_of_eventuallyEq he.symm

/-- A jointly continuous inverse-density time derivative on the spatial
cell gives the derivative of the clamped weight in the supremum norm.
No spatial derivative of the time derivative is required. -/
theorem exists_tangentAppendixClosedWeight_timeDerivative (d : ℝ → TorusLSVData)
    (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (qdot : C(ℝ × Cell, ℝ)) (T τ : ℝ)
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ z : Cell,
      HasDerivAt (fun r => tangentInverseFibreDensity (d r) z.val) (qdot (t,z)) t)
    (hτ : 0 ≤ τ) (hbound : ∀ t ∈ Ioo 0 T, ∀ z : Cell, |qdot (t,z)| ≤ τ) :
    ∃ dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ, Continuous dw ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t ∧ ‖dw t‖ ≤ τ := by
  let _ : CompactSpace Cell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let dw (t : ℝ) := unitRectangleExtension (qdot.curry t)
  have cDw : Continuous dw := unitRectangleExtension.continuous.comp qdot.curry.continuous
  let g : C(ℝ × Cell, ℝ) := ⟨fun p => tangentInverseFibreDensity (d p.1) p.2.val,
    (tangentInverseFibreDensity_jet_continuity d 1 hy hd).value.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨dw, cDw, fun t ht => ⟨?_, ?_⟩⟩
  · have eval : ∀ r ∈ Ioo 0 T, ∀ z : Cell,
        HasDerivAt (fun v => g.curry v z) (qdot.curry r z) r := hderiv
    have hor := hasDerivAt_continuousMap_of_eval g.curry qdot.curry qdot.curry.continuous ht eval
    have dExt : HasDerivAt (fun r => unitRectangleExtension (g.curry r)) (dw t) t :=
      (unitRectangleExtension.hasFDerivAt (x := g.curry t)).comp_hasDerivAt t hor
    exact dExt
  · rw [show dw t = unitRectangleExtension (qdot.curry t) from rfl, norm_unitRectangleExtension]
    exact (ContinuousMap.norm_le _ hτ).mpr fun z => by
      change ‖qdot (t,z)‖ ≤ τ
      simpa only [Real.norm_eq_abs] using hbound t ht z

/-- A positive conditional density and a bound on its time derivative
give the explicit inverse-weight derivative bound in Appendix A. -/
theorem exists_tangentAppendixClosedWeight_timeDerivative_of_conditionalDensity
    (d : ℝ → TorusLSVData) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (π πdot : C(ℝ × Cell, ℝ)) (T π₀ D : ℝ) (hπ₀ : 0 < π₀) (hD : 0 ≤ D)
    (hπ : ∀ t z, π (t,z) = (d t).p z.val / (d t).q z.val.1)
    (hlower : ∀ t z, π₀ ≤ π (t,z))
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ z : Cell, HasDerivAt (fun r => π (r,z)) (πdot (t,z)) t)
    (hbound : ∀ t ∈ Ioo 0 T, ∀ z : Cell, |πdot (t,z)| ≤ D) :
    ∃ dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ, Continuous dw ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t ∧
        ‖dw t‖ ≤ D / π₀^2 := by
  let qdot : C(ℝ × Cell, ℝ) :=
    ⟨fun p => -πdot p / (π p)^2, πdot.continuous.neg.div (π.continuous.pow 2) fun p =>
      pow_ne_zero 2 ((hπ₀.trans_le (hlower p.1 p.2)).ne')⟩
  refine exists_tangentAppendixClosedWeight_timeDerivative d hy hd qdot T (D / π₀^2) ?_
    (div_nonneg hD (sq_nonneg _)) ?_
  · intro t ht z
    have e (r : ℝ) : tangentInverseFibreDensity (d r) z.val = (π (r,z))⁻¹ := by
      rw [hπ, inv_div]
      rfl
    simp_rw [e]
    exact (hderiv t ht z).inv (hπ₀.trans_le (hlower t z)).ne'
  · intro t ht z
    change |-πdot (t,z) / (π (t,z))^2| ≤ _
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (π (t,z)))]
    calc
      _ ≤ D / (π (t,z))^2 := div_le_div_of_nonneg_right (hbound t ht z) (sq_nonneg _)
      _ ≤ D / π₀^2 := div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_left₀ hπ₀.le (hlower t z) 2)

end DufetelleMath.MathematicalFinance
