/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.GeneralTheorem
import LSV.Calibration.V5.Reduction

/-!
# Weak and strong existence for a price-dependent rescaling

The normalized coefficients here satisfy the open-interval hypotheses of
DufetelleMath 2.3. The physical multiplier need not satisfy the anchor
bound or have a price derivative. The same choice of paths, drivers,
occupation density and normalized denominator works for all scales.
-/

open MeasureTheory Set Real ProbabilityTheory
open LSV.Interval LSV.Interval.Clock
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

section Rescaling
variable {d : Interval.Model} {P : Interval.Potential d} {D : Interval.Directions d}
  {B : Interval.Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Interval.Target d}
  {S : CalibratedSolution A B μ}

/-- Condition (9) for the actual scalar marginal. -/
def Scale.Admissible (c : Scale) (S : CalibratedSolution A B μ) : Prop :=
  ∀ᵐ s ∂d.clock, Integrable (fun x => |c.c (s,x)| ^ Real.conjExponent B.h)
    (S.target.Q s : Measure ℝ)

/-- The scale test is automatic for bounded multipliers, irrespective of
the scalar target and the initial law. -/
theorem Scale.admissible_of_bounded (c : Scale) {C : ℝ} (hb : ∀ z, c.c z ≤ C)
    (S : CalibratedSolution A B μ) : c.Admissible S :=
  ae_of_all _ fun s => c.integrable_of_bounded hb (S.target.Q s : Measure ℝ) s
    (Real.HolderConjugate.conjExponent B.one_lt).symm.pos.le

/-- The physical conditional moment and the physical diffusion quotient
on the selected law and on any realization of it. -/
structure Restored.{u} (c : Scale) (S : CalibratedSolution A B μ) : Prop where
  borel : Measurable (c.restore (d.denominator S.p))
  positive : ∀ z, 0 < c.restore (d.denominator S.p) z
  effective : ∀ t x y, d.a (t,x) * c.variance d.V (t,x,y) /
    c.restore (d.denominator S.p) (t,x) = d.variance S.p (t,x,y)
  exact : ∀ {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → Paths d.T}, Measurable X → HasLaw X (S.law : Measure (Paths d.T)) ν →
    ∀ᵐ s ∂d.clock, ∀ hs : s ∈ Icc 0 d.T,
      let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
      let V := fun o => c.variance d.V (s,X o t)
      let M := fun o => c.restore (d.denominator S.p) (s,(X o t).1)
      Integrable V ν ∧ Integrable M ν ∧
        M =ᵐ[ν] ν[V | MeasurableSpace.comap (fun o => (X o t).1) inferInstance]

theorem Scale.Admissible.restored.{u} {c : Scale} (hc : c.Admissible S)
    (hv : Integrable (fun w => |d.V w|^B.h) (d.occupation S.p)) : Restored.{u} c S := by
  refine ⟨c.borel.mul S.denominator.1,fun z => mul_pos (c.positive z) (S.denominator.2 z),
    c.quotient d.a d.V (d.denominator S.p),?_⟩
  intro Ω _ ν _ X hx hl
  have hi := (S.observe_law hx hl).integrable_comp_of_integrable hv
  filter_upwards [hc,hi.prod_right_ae,S.exact_on hx hl] with s hq hpow he
  intro hs
  let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
  let Y := fun o => (X o t).1
  have hy : Measurable Y := (ContinuousMap.measurable_eval t).fst.comp hx
  have hm : ν.map Y = (S.target.Q s : Measure ℝ) := by
    change ν.map ((fun z : Paths d.T => (z t).1) ∘ X) = _
    rw [← Measure.map_map (ContinuousMap.measurable_eval t).fst hx,hl.map_eq]
    exact S.calibration t
  have hp : Integrable (fun o => |d.V (s,X o t)|^B.h) ν := by
    refine hpow.congr (ae_of_all _ fun o => ?_)
    change |d.V (InteriorEquation.PathLaw.sample d (t.val,X o))|^B.h = _
    rw [InteriorEquation.PathLaw.sample_at]
  obtain ⟨hv',_,hm'⟩ := he hs
  rw [← hm] at hq
  exact restore_conditional (c := fun x => c.c (s,x)) B.one_lt hy
    (c.borel.comp (measurable_const.prodMk measurable_id)) hv' hm' hp hq

/-- Weak existence and Lemma 4 for rescalings of the original interval
class. The logarithm controlled by Selected is the normalized one. -/
theorem calibrated_weak_rescaling.{u} (A : Interval.Target d) (B : Interval.Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ S : CalibratedSolution A B μ, Selected S ∧
      ∀ c : Scale, c.Admissible S → Restored.{u} c S := by
  obtain ⟨S,hs,hv⟩ := calibrated_weak_existence_log_moment A B μ hμ
  exact ⟨S,hs,fun _ hc => hc.restored hv⟩

/-- One strong solution map, with the original law, works simultaneously
for every admissible multiplier and every prescribed basis. -/
theorem calibrated_strong_rescaling.{u} (A : Interval.Target d) (B : Interval.Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ)
    (ha : Autonomous d) (hu : FactorUnique d) :
    ∃ S : CalibratedSolution A B μ, Selected S ∧ StronglyRealizable.{u} S ∧
      ∀ c : Scale, c.Admissible S → Restored.{u} c S := by
  obtain ⟨S,hs,h⟩ := calibrated_weak_rescaling.{u} A B μ hμ
  exact ⟨S,hs,hs.strongly_realizable ha hu,h⟩

end Rescaling

/-- Relative-variance existence on the subfamily covered by the normalized
interval construction. The price scale is determined by the input field.
No auxiliary weak law is required as input. The same witness also gives
the autonomous corollary when its additional hypotheses hold. -/
theorem relative_existence.{u} {d : Data} {P : Potential d} {D : Directions d}
    (A : Target d) (B : Bounds P D) (E : AdditionalBounds P) (J : SecondDerivative d)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ)
    (hc : ∀ Z : ScalarRealization (B.target E A J) μ, B.ScaleIntegrable Z.Q) :
    ∃ S : CalibratedSolution (B.target E A J) (B.intervalBounds E) μ,
      Selected S ∧ Restored.{0} d.scale S ∧ Restored.{u} d.scale S ∧
      (∀ w : Interval.Point, d.a (w.1,w.2.1) * d.V w /
        d.scale.restore ((B.model E).denominator S.p) (w.1,w.2.1) = (B.model E).variance S.p w) ∧
      (∀ δ > 0, ∀ K > 0, ∀ r : ℝ, B.Allows r →
        LogRegular d.T ((B.model E).denominator S.p) δ K r) ∧
      (Autonomous (B.model E) → FactorUnique (B.model E) → StronglyRealizable.{u} S) := by
  obtain ⟨S,hs,hv⟩ := calibrated_weak_existence_log_moment
    (B.target E A J) (B.intervalBounds E) μ hμ
  have ha : d.scale.Admissible S := hc S.target
  have hr : Restored.{u} d.scale S := ha.restored hv
  refine ⟨S,hs,ha.restored hv,hr,?_,hs.log_regular,hs.strongly_realizable⟩
  rintro ⟨t,x,y⟩
  have he := hr.effective t x y
  change d.a (t,x) * d.scale.variance d.normalized (t,x,y) /
    d.scale.restore ((B.model E).denominator S.p) (t,x) = _ at he
  rw [d.restore_normalized] at he
  exact he

/-- Read the conditional identity from relative_existence directly with
the original variance V, on the canonical space or any other realization
of the selected law. No rewriting of the normalized interval model is
needed by the caller. -/
theorem Restored.physical.{u} {d : Data} {P : Potential d} {D : Directions d}
    {A : Target d} {B : Bounds P D} {E : AdditionalBounds P} {J : SecondDerivative d}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    {S : CalibratedSolution (B.target E A J) (B.intervalBounds E) μ}
    (h : Restored.{u} d.scale S)
    {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → Paths (B.model E).T} (hx : Measurable X)
    (hl : HasLaw X (S.law : Measure (Paths (B.model E).T)) ν) :
    ∀ᵐ s ∂volume.restrict (Icc 0 d.T), ∀ hs : s ∈ Icc 0 d.T,
      let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
      let V := fun o => d.V (s,X o t)
      let M := fun o => d.scale.restore ((B.model E).denominator S.p) (s,(X o t).1)
      Integrable V ν ∧ Integrable M ν ∧
        M =ᵐ[ν] ν[V | MeasurableSpace.comap (fun o => (X o t).1) inferInstance] := by
  have he := h.exact hx hl
  have hv : d.scale.variance (B.model E).V = d.V := d.restore_normalized
  rw [hv] at he
  exact he

end
end LSV.Calibration.V5
