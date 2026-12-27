/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.OccupationCost

/-!
# Extension of compact-strip estimates to the occupation measure
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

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
variable (h) (S : Strip D)


theorem price_ae {R : ℝ × ℝ → Prop} (hr : ∀ᵐ z ∂S.area, R z) :
    ∀ᵐ w ∂(D.model P).occupation h.p, 0 < w.2.2 ∧ ((w.1,w.2.1) ∈ S.box → R (w.1,w.2.1)) := by
  rw [← S.restrict_base P,ae_restrict_iff' S.borel] at hr
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  have he : ∀ᵐ w ∂(D.model P).occupation h.p, (w.1,w.2.1) ∉ N := by
    refine (ae_map_iff measurable_point.aemeasurable
      ((measurable_fst.prodMk measurable_snd.fst) hm.compl)).mpr ?_
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hz)
  filter_upwards [he,(D.model P).occupation_domain h.p] with w hw hd
  refine ⟨hd.2,fun hx => ?_⟩
  by_contra hb
  exact hw (hn (fun h' => hb (h' hx)))

def StripCharge (h : F.Limit) (c : Convention D) (S : Strip D) : Prop :=
  ∀ η > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ E G : ℝ × ℝ → ℝ, Measurable E ∧
    Measurable G ∧ (∀ z, 0 ≤ E z) ∧ (∀ z, 0 ≤ G z) ∧
    let H := fun z => E z * (F.q.q z * mean h.p z) + G z * F.q.q z
    Integrable H S.area ∧ (∫ z, H z ∂S.area) ≤ η*ε ∧
    ∃ R : ℝ × ℝ → Prop, (∀ᵐ z ∂S.area, R z) ∧
      ∀ t x z y : ℝ, (t,x) ∈ S.box → (t,z) ∈ S.box → R (t,x) → R (t,z) →
        0 < y → y ≤ S.K → |exp x-exp z| ≤ ε →
          h.gap c t (x,y) (z,y) ≤ (E (t,x)*y+G (t,x)) + (E (t,z)*y+G (t,z))

variable {h}

theorem cash_budget (hb : ∀ S : Strip D, h.StripCharge c S) : h.CashBudget c := by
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
  obtain ⟨hj,hj'⟩ := h.charge_integral (me.indicator S.borel) (mg.indicator S.borel)
    (indicator_nonneg (fun z _ => pe z)) (indicator_nonneg (fun z _ => pg z)) (by
      rw [heq,integrable_indicator_iff S.borel,IntegrableOn,S.restrict_base]
      exact hi)
  refine ⟨ε,he,he',charge E' G',charge_measurable (me.indicator S.borel)
    (mg.indicator S.borel),hj,?_,fun w =>
      0 < w.2.2 ∧ ((w.1,w.2.1) ∈ S.box → R (w.1,w.2.1)),?_,?_⟩
  · rw [hj',heq,integral_indicator S.borel,S.restrict_base]
    exact hu
  · exact (h.price_ae S hr).mono fun w hw => ⟨hw,add_nonneg
      (mul_nonneg (indicator_nonneg (fun z _ => pe z) _) hw.1.le)
      (indicator_nonneg (fun z _ => pg z) _)⟩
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

end Limit

end Sequence

end
end LSV.Calibration.CIR
