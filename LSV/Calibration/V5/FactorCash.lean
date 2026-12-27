/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorDrivers
import LSV.StrongExistence.SmallerStopIntegral

/-!
# True price martingale in the prescribed factor filtration
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

open LSV.Interval (martingale_version)

private theorem local_sum {d : OriginalLSVCoefficientValues} (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {A B : Icc (0:ℝ) d.T → Ω → ℝ} {a b : ℝ → Ω → ℝ}
    {J K : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ A a J)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B b K) :
    Locally (fun Y => Martingale Y ℱ μ) ℱ (fun t o => J o t + K o t) μ := by
  obtain ⟨σ,hσ,hm,he,hi⟩ := hJ
  obtain ⟨ρ,hρ,hn,hf,hk⟩ := hK
  let τ (n : ℕ) (o : Ω) := min (σ n o) (ρ n o)
  have ht (n : ℕ) : IsStoppingTime ℱ (fun o => (τ n o : WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min] using (hσ n).min (hρ n)
  refine d.locally_martingale_of_compact_stops hT.le μ ℱ _ ?_ τ ht ?_ ?_ ?_
  · filter_upwards [hi.initial_zero,hk.initial_zero] with o hj ho
    exact (congrArg₂ (· + ·) hj ho).trans (zero_add _)
  · filter_upwards [hm,hn] with o ho hp
    exact ho.min hp
  · filter_upwards [he,hf] with o ⟨n,h1⟩ ⟨m,h2⟩
    refine ⟨max n m,fun k h => ?_⟩
    change min (σ k o).val (ρ k o).val = _
    rw [h1 k ((le_max_left ..).trans h),h2 k ((le_max_right ..).trans h),min_self]
  intro n
  exact (hi.martingale_at_smaller_stop (hT := hT) n (ht n) (fun _ => min_le_left _ _)).add
    (hk.martingale_at_smaller_stop (hT := hT) n (ht n) (fun _ => min_le_right _ _))
theorem Driven.true_price (h : Driven S ν ℱ X W)
    (hx : Measurable X) (hl : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (ha : StronglyAdapted ℱ (fun t o => X o t)) :
    Martingale (fun t o => exp (X o t).1) ℱ ν := by
  let : Fact (0 ≤ d.T) := ⟨d.T_pos.le⟩
  let : Fact (0 ≤ (pathHorizon d.T).T) := ⟨d.T_pos.le⟩
  obtain ⟨J,K,L,hJ,hK,_,hE⟩ := h
  let F (t : Icc (0:ℝ) d.T) (z : Paths d.T) := exp (z t).1
  let Z (t : Icc (0:ℝ) d.T) (o : Ω) := (J o t + K o t) + F (origin d) (X o)
  have he (t : Icc (0:ℝ) d.T) : Z t =ᵐ[ν] F t ∘ X :=
    hE.mono fun _ hz => (add_comm _ _).trans ((hz t).1.trans (add_assoc ..)).symm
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
    ((hJ.stronglyAdapted t).add (hK.stronglyAdapted t)).add (h₀.mono (ℱ.mono bot_le))
  have hloc : Locally (fun Y => Martingale Y ℱ ν) ℱ (fun t o => J o t + K o t) ν :=
    local_sum (d := pathHorizon d.T) d.T_pos hJ hK
  have hz : Martingale Z ℱ ν := by
    refine ae_nonnegative_local_martingale_of_constant_expectation ν ℱ Z ha'
      (fun t => (hi t).congr (he t).symm) ?_
      (local_martingale_add_initial ν ℱ _ hloc _ h₀ (hi (origin d))) ?_
    · filter_upwards [hE] with o ho t
      exact (exp_pos _).le.trans_eq ((ho t).1.trans ((add_assoc ..).trans (add_comm ..)))
    intro s t hst
    rw [hm,hm]
    have hu := S.price.setIntegral_eq hst MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact hu.symm
  exact martingale_version hz (fun t => Real.continuous_exp.comp_stronglyMeasurable (ha t).fst) he

end FactorDrivers


end
end LSV.Calibration.V5
