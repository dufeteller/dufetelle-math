/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Transfer

/-!
# Law preservation, exact conditional calibration and true martingality on the input basis
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

open Clock OriginalLSVCoefficientValues
variable {S : CalibratedSolution A B μ}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

def ExactOn (S : CalibratedSolution A B μ) (ν : Measure Ω) (X : Ω → Paths d.T) : Prop :=
  ∀ᵐ s ∂d.clock, ∀ hs : s ∈ Icc 0 d.T,
    let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
    let V := fun o => d.V (s,X o t)
    let M := fun o => d.denominator S.p (s,(X o t).1)
    Integrable V ν ∧ Integrable M ν ∧
      M =ᵐ[ν] ν[V | MeasurableSpace.comap (fun o => (X o t).1) inferInstance]

theorem CalibratedSolution.exact_on (S : CalibratedSolution A B μ)
    (hx : Measurable X) (hl : HasLaw X (S.law : Measure (Paths d.T)) ν) :
    ExactOn S ν X := by
  have hp : MeasurePreserving X ν (S.law : Measure (Paths d.T)) := ⟨hx,hl.map_eq⟩
  filter_upwards [S.exact] with s h
  intro hs
  obtain ⟨hv,hm,he⟩ := h hs
  let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
  exact ⟨hp.integrable_comp_of_integrable hv,hp.integrable_comp_of_integrable hm,
    DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law ν
      (S.law : Measure (Paths d.T)) X hx hl.map_eq (fun z => (z t).1)
      (ContinuousMap.measurable_eval _).fst (fun z => d.V (s,z t))
      (fun x => d.denominator S.p (s,x))
      (S.denominator.1.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable hv he⟩

theorem CashEquation.true_price (h : CashEquation S ν ℱ X W)
    (hx : Measurable X) (hl : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (ha : StronglyAdapted ℱ (fun t o => X o t)) :
    Martingale (fun t o => exp (X o t).1) ℱ ν := by
  let : Fact (0 ≤ d.T) := ⟨d.T_pos.le⟩
  let : Fact (0 ≤ (pathHorizon d.T).T) := ⟨d.T_pos.le⟩
  obtain ⟨J,hJ,hE⟩ := h
  let F (t : Icc (0:ℝ) d.T) (z : Paths d.T) := exp (z t).1
  let Z (t : Icc (0:ℝ) d.T) (o : Ω) := J o t + F (origin d) (X o)
  have he (t : Icc (0:ℝ) d.T) : Z t =ᵐ[ν] F t ∘ X :=
    hE.mono fun _ hz => (add_comm _ _).trans (hz t).symm
  have hp : MeasurePreserving X ν (S.law : Measure (Paths d.T)) := ⟨hx,hl.map_eq⟩
  have hi (t : Icc (0:ℝ) d.T) : Integrable (F t ∘ X) ν :=
    hp.integrable_comp_of_integrable (S.price.integrable t)
  have h₀ : StronglyMeasurable[ℱ ⊥] (F (origin d) ∘ X) :=
    Real.continuous_exp.comp_stronglyMeasurable (ha ⊥).fst
  have hm (t : Icc (0:ℝ) d.T) :
      (∫ o, Z t o ∂ν) = ∫ z, F t z ∂(S.law : Measure (Paths d.T)) := by
    refine (integral_congr_ae (he t)).trans ?_
    rw [← hl.map_eq,integral_map hx.aemeasurable
      ((ContinuousMap.measurable_eval t).fst.exp.aestronglyMeasurable)]
    rfl
  have ha' : StronglyAdapted ℱ Z := fun t =>
    (hJ.stronglyAdapted t).add (h₀.mono (ℱ.mono bot_le))
  have hloc : Locally (fun Y => Martingale Y ℱ ν) ℱ (fun t o => J o t) ν := hJ.locally
  have hz : Martingale Z ℱ ν := by
    refine ae_nonnegative_local_martingale_of_constant_expectation ν ℱ Z ha'
      (fun t => (hi t).congr (he t).symm) ?_
      (local_martingale_add_initial ν ℱ _ hloc _ h₀ (hi (origin d))) ?_
    · filter_upwards [hE] with o ho t
      exact (exp_pos _).le.trans_eq (ho t |>.trans (add_comm _ _))
    intro s t hst
    rw [hm,hm]
    have hu := S.price.setIntegral_eq hst MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact hu.symm
  exact martingale_version hz (fun t => Real.continuous_exp.comp_stronglyMeasurable (ha t).fst) he

/-- All conclusions refer to the same process, moment and original path law. -/
structure Realizes (S : CalibratedSolution A B μ) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ × ℝ) (W X : Ω → Paths d.T) : Prop where
  borel : Measurable X
  adapted : StronglyAdapted ℱ (fun t o => X o t)
  initial : ∀ᵐ o ∂ν, X o (origin d) = ξ o
  law : HasLaw X (S.law : Measure (Paths d.T)) ν
  nonexit : ∀ᵐ o ∂ν, ∀ t, (X o t).2 ∈ d.I
  log_price : PriceEquation S ν ℱ X W
  factor : FactorEquation d ν ℱ X W
  cash : CashEquation S ν ℱ X W
  exact : ExactOn S ν X
  calibration : ∀ t : Icc (0:ℝ) d.T, ν.map (fun o => (X o t).1) = (S.target.Q t.val : Measure ℝ)
  price : Martingale (fun t o => exp (X o t).1) ℱ ν
  occupation : (d.clock.prod ν).map (d.observe X) =
    d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended S.p w))
  regularity : ∀ δ > 0, ∀ r : ℝ, B.Allows r → Sobolev d (d.extended S.p) δ r

end
end LSV.Interval
