/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedMean

/-!
# One band bound simultaneous for all calibrated laws at a fixed conditional mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


open LSV.Interval (point measurable_point)
open Physical
variable {g k : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {ξ : Ω → ℝ × ℝ}


def SharedBudget (h : F.Curve) (c : Convention D) : Prop :=
  ∀ δ > 0, δ < D.T → ∀ K > 0, ∀ η > 0,
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ f : Point → ℝ, Measurable f ∧
      ∃ S : Point → Prop, (∀ g : F.Curve, h.SameMean g →
        Integrable f ((D.model P).occupation g.p) ∧
        (∫ w, f w ∂(D.model P).occupation g.p) ≤ η*ε ∧
        ∀ᵐ w ∂(D.model P).occupation g.p, S w ∧ 0 ≤ f w) ∧
      ∀ t ∈ Icc δ D.T, ∀ x z : ℝ × ℝ, S (t,x) → S (t,z) → x.2 = z.2 →
        ‖x‖ ≤ K → ‖z‖ ≤ K → |exp x.1-exp z.1| ≤ ε →
          h.gap c t x z ≤ f (t,x) + f (t,z)

theorem shared_budget (hb : ∀ S : Strip D, h.StripCharge c S) : h.SharedBudget c := by
  intro δ hδ ht K hK η hη
  let S : Strip D := ⟨δ,hδ,ht,K,hK⟩
  obtain ⟨ε,he,he',E,G,me,mg,pe,pg,hi,hu,R,hr,hgood⟩ := hb S η hη
  let H := fun z => E z * (F.q.q z * mean h.p z) + G z * F.q.q z
  let E' := S.box.indicator E
  let G' := S.box.indicator G
  have heq : (fun z => E' z * (F.q.q z * mean h.p z) + G' z * F.q.q z) =
      S.box.indicator H := by
    funext z
    by_cases hz : z ∈ S.box <;> simp [E',G',H,hz]
  refine ⟨ε,he,he',charge E' G',charge_measurable (me.indicator S.borel)
    (mg.indicator S.borel),fun w =>
      0 < w.2.2 ∧ ((w.1,w.2.1) ∈ S.box → R (w.1,w.2.1)),?_,?_⟩
  · intro g e
    have hh : (fun z => E' z * (F.q.q z * mean g.p z) + G' z * F.q.q z)
        =ᵐ[(D.model P).base] S.box.indicator H := by
      rw [← heq]
      filter_upwards [e.base] with z hz
      rw [hz]
    obtain ⟨hj,hj'⟩ := g.charge_integral (me.indicator S.borel) (mg.indicator S.borel)
      (indicator_nonneg (fun z _ => pe z)) (indicator_nonneg (fun z _ => pg z)) (by
        rw [integrable_congr hh,integrable_indicator_iff S.borel,IntegrableOn,S.restrict_base]
        exact hi)
    refine ⟨hj,?_,(g.price_ae S hr).mono fun w hw => ⟨hw,add_nonneg
      (mul_nonneg (indicator_nonneg (fun z _ => pe z) _) hw.1.le)
      (indicator_nonneg (fun z _ => pg z) _)⟩⟩
    rw [hj',integral_congr_ae hh,integral_indicator S.borel,S.restrict_base]
    exact hu
  intro t ht' x z h1 h2 hz hx hz' hd
  have hx' : (t,x.1) ∈ S.box := ⟨ht',abs_le.mp ((le_max_left _ _).trans hx)⟩
  have hz'' : (t,z.1) ∈ S.box := ⟨ht',abs_le.mp ((le_max_left _ _).trans hz')⟩
  have hy : x.2 ≤ S.K := (le_abs_self _).trans ((le_max_right _ _).trans hx)
  have hh := hgood t x.1 z.1 x.2 hx' hz'' (h1.2 hx') (h2.2 hz'') h1.1 hy hd
  rcases x with ⟨x,y⟩
  rcases z with ⟨z,u⟩
  change y = u at hz
  subst u
  simpa only [charge,E',G',indicator_of_mem hx',indicator_of_mem hz''] using hh

end Curve

end Reference

end
end LSV.Calibration.CIR
