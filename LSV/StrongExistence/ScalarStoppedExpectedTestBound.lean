/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarAbsorbingMaximum
import LSV.BoundedQuantitativeGronwall

/-! A stopped expected test with a generator budget yields a uniform expectation bound. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {T : ℝ} (hT : 0 ≤ T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ[" t "]" => volume.restrict (Ioc (0 : ℝ) t)

/-- The generator inequality transfers to the stopped test expectation by Fubini
and Gronwall. The bound on a single stopped test serves only to justify these operations. -/
theorem scalarExpectedStoppedTest_le_exp
    (X : Ω → C(Θ,ℝ)) (hX : Measurable X) (σ : Ω → Θ) (hσ : Measurable σ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (G : ℝ × ℝ → ℝ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂μ, ∀ t : Θ, 0 ≤ φ (X ξ (min t (σ ξ))) ∧ φ (X ξ (min t (σ ξ))) ≤ B)
    (hGenI : Integrable (fun w : Ω × ℝ =>
      if w.2 ≤ (σ w.1).val then G (w.2,X w.1 (scalarTimeClamp T hT w.2)) else 0) (μ.prod τ[T]))
    (hGen : ∀ᵐ w : Ω × ℝ ∂μ.prod τ[T],
      w.2 ≤ (σ w.1).val → G (w.2,X w.1 (scalarTimeClamp T hT w.2)) ≤
        C*φ (X w.1 (scalarTimeClamp T hT w.2)))
    (hTest : ∀ t : Θ, HasScalarExpectedStoppedTest hT μ X σ φ G t)
    (t : Θ) :
    (∫ ξ, φ (X ξ (min t (σ ξ))) ∂μ) ≤
      (∫ ξ, φ (X ξ ⟨0,le_rfl,hT⟩) ∂μ)*Real.exp (C*t.val) := by
  let t₀ : Θ := ⟨0,le_rfl,hT⟩
  let z (w : Ω × ℝ) := φ (X w.1 (min (scalarTimeClamp T hT w.2) (σ w.1)))
  let E (r : ℝ) := ∫ ξ, z (ξ,r) ∂μ
  let K (w : Ω × ℝ) := if w.2 ≤ (σ w.1).val then G (w.2,X w.1 (scalarTimeClamp T hT w.2)) else 0
  let A := ∫ ξ, φ (X ξ t₀) ∂μ
  let clamp : ℝ → Θ := scalarTimeClamp T hT
  have hc : Measurable clamp := (scalarTimeClamp T hT).continuous.measurable
  have hZ : Measurable z :=
    hφ.comp (continuous_eval.measurable.comp
      ((hX.comp measurable_fst).prodMk ((hc.comp measurable_snd).min (hσ.comp measurable_fst))))
  have hE : Measurable E := hZ.stronglyMeasurable.integral_prod_left'.measurable
  have hBound' (r : ℝ) : ∀ᵐ ξ ∂μ, 0 ≤ z (ξ,r) ∧ z (ξ,r) ≤ B :=
    hBound.mono fun ξ hξ => hξ (clamp r)
  have hIntegrable (r : ℝ) : Integrable (fun ξ => z (ξ,r)) μ :=
    (integrable_const B).mono' (hZ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((hBound' r).mono fun ξ hξ => (Real.norm_of_nonneg hξ.1).trans_le hξ.2)
  have hEBound (r : ℝ) (_ : r ∈ Icc 0 T) : 0 ≤ E r ∧ E r ≤ B := by
    refine ⟨integral_nonneg_of_ae ((hBound' r).mono fun _ hz => hz.1),?_⟩
    exact (integral_mono_ae (hIntegrable r) (integrable_const B)
      ((hBound' r).mono fun _ hz => hz.2)).trans_eq (by simp)
  have hA : 0 ≤ A := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hBound] with ξ hξ
    change 0 ≤ φ (X ξ t₀)
    have hMin : min t₀ (σ ξ) = t₀ := min_eq_left (σ ξ).prop.1
    exact hMin ▸ (hξ t₀).1
  have hPos : ∀ᵐ w : Ω × ℝ ∂μ.prod τ[T], 0 ≤ z w ∧ z w ≤ B := by
    have hm : MeasurableSet {w | 0 ≤ z w ∧ z w ≤ B} :=
      (measurableSet_le measurable_const hZ).inter (measurableSet_le hZ measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hBound] with ξ hξ
    exact ae_of_all _ fun r => hξ (clamp r)
  have hDom : ∀ᵐ w : Ω × ℝ ∂μ.prod τ[T], K w ≤ C*z w := by
    filter_upwards [hGen,hPos] with w hg hw
    by_cases h : w.2 ≤ (σ w.1).val
    · have hMin : min (scalarTimeClamp T hT w.2) (σ w.1) = scalarTimeClamp T hT w.2 := by
        apply min_eq_left
        change max 0 (min T w.2) ≤ (σ w.1).val
        exact max_le (σ w.1).prop.1 ((min_le_right _ _).trans h)
      simpa only [K,z,ite_eq_left h,hMin] using hg h
    · simpa only [K,ite_eq_right h] using mul_nonneg hC hw.1
  have hInt : Integrable z (μ.prod τ[T]) :=
    (integrable_const B).mono' hZ.aestronglyMeasurable
      (hPos.mono fun w hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)
  have hClamp (r : ℝ) (hr : r ∈ Icc 0 T) : clamp r = ⟨r,hr⟩ :=
    Subtype.ext (scalarTimeClamp_value T hT r hr)
  have hIneq (r : ℝ) (hr : r ∈ Icc 0 T) : E r ≤ A+C*(∫ a in Ioc 0 r,E a) := by
    have hLe : μ.prod τ[r] ≤ μ.prod τ[T] :=
      Measure.prod_mono le_rfl (Measure.restrict_mono_set _ (Ioc_subset_Ioc le_rfl hr.2))
    have hM : Integrable z (μ.prod τ[r]) := hInt.mono_measure hLe
    have hg : ∫ w, K w ∂μ.prod τ[r] ≤ C*(∫ a in Ioc 0 r,E a) := by
      calc
        _ ≤ ∫ w, C*z w ∂μ.prod τ[r] :=
          integral_mono_ae (hGenI.mono_measure hLe) (hM.const_mul C) (ae_mono hLe hDom)
        _ = C*(∫ w, z w ∂μ.prod τ[r]) := integral_const_mul C _
        _ = _ := congrArg (C*·) (integral_prod_symm z hM)
    have hId : E r-A = ∫ w, K w ∂μ.prod τ[r] := by
      have hh := hTest ⟨r,hr⟩
      change ((∫ ξ, φ (X ξ (min ⟨r,hr⟩ (σ ξ))) ∂μ) - A) = ∫ w, K w ∂μ.prod τ[r] at hh
      simpa only [E,z,show scalarTimeClamp T hT r = ⟨r,hr⟩ from hClamp r hr] using hh
    linarith only [hId,hg]
  have h := bounded_le_of_integral_gronwall E T C B A hC hB hA hE hEBound hIneq t.val t.prop
  have ht : scalarTimeClamp T hT t.val = t := hClamp t.val t.prop
  simpa only [E,z,ht] using h

end LSV
