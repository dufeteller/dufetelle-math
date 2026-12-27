/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungLimit

/-!
# Two disintegrations of the same truncated space-time law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)


namespace Step
variable (V : Step D P μ n) {f : Cylinder → ℝ}

theorem time_transfer (hi : Integrable (fun z => V.h.p z * f z) (D.model P).cylinder) :
    (∫ t, ∫ w, f ((t,w.1),w.2) ∂(V.law t : Measure (ℝ × ℝ)) ∂(D.model P).clock) =
      ∫ z, V.h.p z*f z ∂(D.model P).cylinder := by
  let G := fun z => V.h.p z*f z
  have he : (∫ z, G z ∂(D.model P).cylinder) =
      ∫ t, (∫ x, ∫ y, G ((t,x),y) ∂(D.model P).factor) ∂(D.model P).clock := by
    rw [integral_prod G hi]
    have ha := hi.integral_prod_left
    rw [Model.base_eq] at ha ⊢
    exact integral_prod _ ha
  rw [he]
  refine integral_congr_ae ?_
  filter_upwards [V.h.slices,(D.model P).slice_integrable hi] with t hs ht
  rw [law,hs,Model.sliceLaw,integral_withDensity_ofReal _ _
    (Model.slice_measurable V.h.measurable t).aemeasurable (ae_of_all _ fun _ =>
    V.h.nonnegative _)]
  exact integral_prod _ ht

theorem price_transfer (hi : Integrable (fun z => V.h.p z * f z) (D.model P).cylinder) :
    (∫ z, ∫ y, f (z,y) ∂((V.sample z).law : Measure ℝ) ∂base D P μ) =
      ∫ z, V.h.p z*f z ∂(D.model P).cylinder := by
  rw [integral_prod _ hi]
  have hg : (fun z => ∫ y, f (z,y) ∂((V.sample z).law : Measure ℝ)) =ᵐ[base D P μ]
      fun z => ∫ y, f (z,y) ∂V.sectionLaw z :=
    V.graph_ae.mono (fun _ hz => by dsimp only; rw [hz.1])
  rw [integral_congr_ae hg,(V.transfer _).2]
  apply integral_congr_ae
  filter_upwards [V.h.fibres] with z hz
  have hm : Measurable (fun y => V.h.conditional (z,y)) := V.h.conditional_measurable.comp
    (measurable_const.prodMk measurable_id)
  rw [sectionLaw,Rigidity.tilt_integral hm hz.nonnegative,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_assoc,Sequence.Limit.conditional,mul_div_cancel₀ _ hz.positive.ne']

theorem transfer_eq (hi : Integrable (fun z => V.h.p z * f z) (D.model P).cylinder) :
    (∫ z, ∫ y, f (z,y) ∂((V.sample z).law : Measure ℝ) ∂base D P μ) =
      ∫ t, ∫ w, f ((t,w.1),w.2) ∂(V.law t : Measure (ℝ × ℝ)) ∂(D.model P).clock :=
  (V.price_transfer hi).trans (V.time_transfer hi).symm

end Step

end FirstMoment

end
end LSV.Calibration.CIR
