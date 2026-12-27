/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalves

/-!
# Reflection of a prescribed pair and realization of the three-halves coordinate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace LSV.Calibration.V5
noncomputable section


open ProbabilityTheory OriginalLSVCoefficientValues LSV.Interval.Clock
open LSV.Interval (pathHorizon)
namespace CIRLoading

variable {H : Inputs} {O : Orders H} {B : Bounds O.potential (directions H)}
  {A : Target (data H)} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {S : Solution A B μ Q}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω)}
  {X W : Ω → Paths H.T} {ξ : Ω → ℝ × ℝ}

def flipFirst {T : ℝ} (z : Paths T) : Paths T :=
  ⟨fun t => (-(z t).1,(z t).2),z.continuous.fst.neg.prodMk z.continuous.snd⟩

omit [IsProbabilityMeasure ν] in
theorem flipped (hw : BrownianPair (data H) ν ℱ W) :
    BrownianPair (data H) ν ℱ (flipFirst ∘ W) := by
  let f := Prod.map (fun x : ℝ => -x) (id : ℝ → ℝ)
  have hf : Measurable f := measurable_id.neg.prodMap measurable_id
  have he (s t : Icc (0:ℝ) H.T) :
      (fun w => (flipFirst ∘ W) w t-(flipFirst ∘ W) w s) = f ∘ (fun w => W w t-W w s) := by
    funext w
    apply Prod.ext
    · change -(W w t).1- -(W w s).1 = -((W w t).1-(W w s).1)
      ring
    rfl
  refine ⟨Mesh.reflect_brownian (d := pathHorizon H.T) (hT := H.pos) hw.first,hw.second,
    fun s t hst => ?_,fun s t hst => ?_⟩
  · erw [he s t]
    exact indep_of_indep_of_le_right (hw.independent s t hst)
      ((hf.comp (comap_measurable (fun o => W o t-W o s))).comap_le)
  erw [he s t]
  have hm : Measurable (fun o => W o t-W o s) :=
    ((hw.adapted t).mono (ℱ.le t) le_rfl).sub ((hw.adapted s).mono (ℱ.le s) le_rfl)
  refine ⟨(hf.comp hm).aemeasurable,?_⟩
  erw [← Measure.map_map hf hm,(hw.increments s t hst).map_eq]
  have hh (v : ℝ≥0) : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map f =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    unfold f
    rw [← Measure.map_prod_map _ _ (show Measurable (fun x : ℝ => -x) from measurable_id.neg)
      measurable_id,gaussianReal_map_neg,neg_zero,Measure.map_id]
  exact hh _

theorem pure (hz : H.g₁ = 0) : 0 < H.g₂ := by linarith [H.live]

theorem on_inputs (hz : H.g₁ = 0) (hw : BrownianPair (data H) ν ℱ W)
    (h : FactorDrivers.Realizes S ν (relativeCompletedFiltration ν ℱ) ξ (flipFirst ∘ W) X) :
    ThreeHalves (pathHorizon H.T) H.pos H H.g₂ ν (relativeCompletedFiltration ν ℱ)
      (fun t w => (W w t).1) (fun t w => reciprocal H.g₂ (X w t).2) := by
  obtain ⟨_,_,L,_,_,hl,he⟩ := h.driven
  let Y (w : Ω) : C(Icc (0:ℝ) H.T,ℝ) := ⟨fun t => (X w t).2,(X w).continuous.snd⟩
  have hh := three_halves (d := pathHorizon H.T) (hT := H.pos) (X := Y) (M := L)
    (W := fun t w => -(W w t).1) H (pure hz)
    (relativeCompletedFiltration_idempotent ν ℱ)
    (Mesh.reflect_brownian (d := pathHorizon H.T) (hT := H.pos) hw.first.relativeCompleted)
    (fun w => (W w).continuous.fst.neg) (fun t => (h.adapted t).snd) h.nonexit hl
    (he.mono (fun w hw t => (hw t).2))
  simp only [neg_neg] at hh
  exact hh

omit [IsProbabilityMeasure ν] in
theorem exact_reciprocal (hz : H.g₁ = 0) (h : ExactOn S ν X) :
    ∀ᵐ s ∂(data H).scalarModel.clock, ∀ hs : s ∈ Icc 0 H.T,
      let t : Icc (0:ℝ) H.T := ⟨s,hs⟩
      let V := fun w => reciprocal H.g₂ (X w t).2
      let D := fun w => (data H).physical S.p (s,(X w t).1)
      Integrable V ν ∧ Integrable D ν ∧
        D =ᵐ[ν] ν[V | MeasurableSpace.comap (fun w => (X w t).1) inferInstance] := by
  have hv (s : ℝ) (z : ℝ × ℝ) : (data H).V (s,z) = reciprocal H.g₂ z.2 := by
    change variance H z.2 = _
    simp [variance,loading,hz,reciprocal]
  unfold ExactOn at h
  simp only [hv] at h
  exact h

end CIRLoading

end
end LSV.Calibration.V5
