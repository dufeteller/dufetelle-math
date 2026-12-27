/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Transfer

/-!
# Calibration and true price after transfer to any prescribed inputs
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}

open LSV.Interval (martingale_version)
open OriginalLSVCoefficientValues
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

def ExactOn (S : Solution A B μ Q) (ν : Measure Ω) (X : Ω → Paths d.T) : Prop :=
  ∀ᵐ s ∂d.scalarModel.clock, ∀ hs : s ∈ Icc 0 d.T,
    let t : Icc (0:ℝ) d.T := ⟨s,hs⟩
    let V := fun o => d.V (s,X o t)
    let M := fun o => d.physical S.p (s,(X o t).1)
    Integrable V ν ∧ Integrable M ν ∧
      M =ᵐ[ν] ν[V | MeasurableSpace.comap (fun o => (X o t).1) inferInstance]

theorem Solution.exact_on (S : Solution A B μ Q) (hc : B.ScaleIntegrable Q)
    (hx : Measurable X) (hl : HasLaw X (S.law : Measure (Paths d.T)) ν) :
    ExactOn S ν X := by
  let Z := fun t o => Solution.observe d t (X o)
  have hm (t : ℝ) : Measurable (Z t) := (ContinuousMap.measurable_eval _).comp hx
  have he : ∀ᵐ t ∂d.scalarModel.clock, ν.map (Z t) = (S.ν t : Measure (ℝ × ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ν.map (Solution.observe d t ∘ X) = _
    rw [← Measure.map_map (show Measurable (Solution.observe d t) from
      ContinuousMap.measurable_eval _) hx,hl.map_eq]
    unfold Solution.observe
    change t ∈ Icc 0 d.T at ht
    rw [S.path.marginal,scalarTimeClamp_value _ _ _ ht]
  filter_upwards [S.equation.physical_conditional hc ν Z hm he] with t ht hs
  have hh : Z t = fun o => X o ⟨t,hs⟩ := by
    have hu : scalarTimeClamp d.T d.T_pos.le t = ⟨t,hs⟩ :=
      Subtype.ext (scalarTimeClamp_value _ _ _ hs)
    simp only [Z,Solution.observe,hu]
  rw [hh] at ht
  exact ht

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
structure Realizes (S : Solution A B μ Q) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ × ℝ) (W X : Ω → Paths d.T) : Prop where
  borel : Measurable X
  adapted : StronglyAdapted ℱ (fun t o => X o t)
  initial : ∀ᵐ o ∂ν, X o (origin d) = ξ o
  law : HasLaw X (S.law : Measure (Paths d.T)) ν
  nonexit : ∀ᵐ o ∂ν, ∀ t, (X o t).2 ∈ d.I
  log_price : LogPriceEquation S ν ℱ X W
  factor : FactorEquation d ν ℱ X W
  cash : CashEquation S ν ℱ X W
  exact : ExactOn S ν X
  calibration : ∀ t : Icc (0:ℝ) d.T, ν.map (fun o => (X o t).1) = (Q t.val : Measure ℝ)
  price : Martingale (fun t o => exp (X o t).1) ℱ ν
  occupation : (d.scalarModel.clock.prod ν).map (d.observe X) =
    d.scalarModel.ambient.withDensity (fun w => ENNReal.ofReal (d.scalarModel.extended S.p w))
  regularity : ∀ δ > 0, ∀ r : ℝ, B.Allows r → Interval.Sobolev d.scalarModel (d.scalarModel.extended S.p) δ r

end
end LSV.Calibration.V5
