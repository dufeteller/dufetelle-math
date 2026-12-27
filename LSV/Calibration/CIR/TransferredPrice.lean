/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CashSum
import LSV.Calibration.CIR.Transfer

/-!
# The true martingale property in the enlarged filtration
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

theorem DrivenCash.true_price (hc : h.DrivenCash c ν ℱ X W) (hs : h.WeakSolution L)
    (hx : Measurable X) (hl : HasLaw X (L : Measure (Paths D.T)) ν)
    (ha : StronglyAdapted ℱ (fun t o => X o t)) :
    Martingale (fun t o => exp (X o t).1) ℱ ν := by
  let : Fact (0 ≤ D.T) := ⟨D.pos.le⟩
  let : Fact (0 ≤ (pathHorizon D.T).T) := ⟨D.pos.le⟩
  obtain ⟨J,K,hJ,hK,hE⟩ := hc
  let F (t : Icc (0:ℝ) D.T) (z : Paths D.T) := exp (z t).1
  let Z (t : Icc (0:ℝ) D.T) (o : Ω) := (J o t + K o t) + F (origin D) (X o)
  have he (t : Icc (0:ℝ) D.T) : Z t =ᵐ[ν] F t ∘ X :=
    hE.mono fun _ hz => (add_comm _ _).trans (by
      simp only [F,origin]
      simpa [cashRow,planarPathCoefficientIntegral] using! (hz t).symm)
  have hp : MeasurePreserving X ν (L : Measure (Paths D.T)) := ⟨hx,hl.map_eq⟩
  have hi (t : Icc (0:ℝ) D.T) : Integrable (F t ∘ X) ν :=
    hp.integrable_comp_of_integrable (hs.true_price.integrable t)
  have h₀ : StronglyMeasurable[ℱ ⊥] (F (origin D) ∘ X) :=
    Real.continuous_exp.comp_stronglyMeasurable (ha ⊥).fst
  have hm (t : Icc (0:ℝ) D.T) :
      (∫ o, Z t o ∂ν) = ∫ z, F t z ∂(L : Measure (Paths D.T)) := by
    refine (integral_congr_ae (he t)).trans ?_
    rw [← hl.map_eq,integral_map hx.aemeasurable
      ((ContinuousMap.measurable_eval t).fst.exp.aestronglyMeasurable)]
    rfl
  have ha' : StronglyAdapted ℱ Z := fun t =>
    ((hJ.stronglyAdapted t).add (hK.stronglyAdapted t)).add (h₀.mono (ℱ.mono bot_le))
  have hloc : Locally (fun Y => Martingale Y ℱ ν) ℱ (fun t o => J o t + K o t) ν :=
    local_sum (d := pathHorizon D.T) D.pos hJ hK
  have hz : Martingale Z ℱ ν := by
    refine ae_nonnegative_local_martingale_of_constant_expectation ν ℱ Z ha'
      (fun t => (hi t).congr (he t).symm) ?_
      (local_martingale_add_initial ν ℱ _ hloc _ h₀ (hi (origin D))) ?_
    · filter_upwards [hE] with o ho t
      have hh : exp (X o t).1 = (J o t + K o t) + F (origin D) (X o) := by
        rw [add_comm]
        simpa [cashRow,planarPathCoefficientIntegral,F,origin] using! ho t
      exact (exp_pos _).le.trans_eq hh
    intro s t hst
    rw [hm,hm]
    have hu := hs.true_price.setIntegral_eq hst MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact hu.symm
  exact martingale_version hz (fun t => Real.continuous_exp.comp_stronglyMeasurable (ha t).fst) he

end Limit

end Sequence

end
end LSV.Calibration.CIR
