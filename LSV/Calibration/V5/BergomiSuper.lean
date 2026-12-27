/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiBarrier

/-!
# A supermartingale inequality on every event of the past
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}

variable {P : Potential (data H)} {D : Directions (data H)} {A : Target (data H)}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  (S : Solution A B μ Q)


namespace Barrier
variable (G : Barrier H)
  {s t : Icc (0:ℝ) (data H).T} {E : Set (Paths (data H).T)}

def read (r : Icc (0:ℝ) (data H).T) (z : Paths (data H).T) := G.u (r.val,(z r).2)

theorem trunc (hst : s ≤ t) (hE : MeasurableSet[planarNaturalPathFiltration (data H).T s] E)
    (n : ℕ) :
    Integrable (fun z => primitive n (G.read t z)) (S.law : Measure (Paths (data H).T)) ∧
    (∫ z in E, primitive n (G.read t z) ∂(S.law : Measure (Paths (data H).T))) ≤
      ∫ z in E, primitive n (G.read s z) ∂(S.law : Measure (Paths (data H).T)) := by
  obtain ⟨J,hv,hj⟩ := G.test n
  have he (r : Icc (0:ℝ) (data H).T) :
      (fun z => J.observable r z + primitive n (n+1)) = fun z => primitive n (G.read r z) := by
    funext z
    rw [BarrierTest.observable,hv,sub_add_cancel]
    rfl
  have hi (r : Icc (0:ℝ) (data H).T) := J.observable_integrable S.law r
  have hk := S.nonincrease J hj s t hst E hE
  rw [← he t,← he s]
  refine ⟨(hi t).fun_add (integrable_const _),?_⟩
  rw [integral_add (hi t).integrableOn (integrable_const _),
    integral_add (hi s).integrableOn (integrable_const _)]
  exact add_le_add_left hk _

theorem event (hst : s ≤ t) (hE : MeasurableSet[planarNaturalPathFiltration (data H).T s] E)
    (hi : Integrable (G.read s) (S.law : Measure (Paths (data H).T))) :
    IntegrableOn (G.read t) E (S.law : Measure (Paths (data H).T)) ∧
    (∫ z in E, G.read t z ∂(S.law : Measure (Paths (data H).T))) ≤
      ∫ z in E, G.read s z ∂(S.law : Measure (Paths (data H).T)) := by
  have hp (r : Icc (0:ℝ) (data H).T) (z : Paths (data H).T) : 0 ≤ G.read r z := G.nonneg _ r.2 _
  apply LSV.nonnegative_fatou_bound (fun n z => primitive n (G.read t z)) _ _
    (fun n => (G.trunc S hst hE n).1.integrableOn)
  · exact (G.cu.measurable.comp (measurable_const.prodMk
      (ContinuousMap.measurable_eval t).snd)).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun z => (primitive_bounds n (hp t z)).1
  · exact ae_of_all _ (hp t)
  · intro n
    exact (G.trunc S hst hE n).2.trans (integral_mono
      (G.trunc S (le_refl s) hE n).1.integrableOn hi.integrableOn
        (fun z => (primitive_bounds n (hp s z)).2))
  exact ae_of_all _ fun z => tendsto_const_nhds.congr'
    ((primitive_eventually (hp t z)).mono fun _ he => he.symm)

theorem integrable (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
    (t : Icc (0:ℝ) (data H).T) : Integrable (G.read t) (S.law : Measure (Paths (data H).T)) := by
  have hh : ∀ᵐ z ∂(S.law : Measure (Paths (data H).T)), (z (origin (data H))).2 = 0 := by
    rw [← S.initial] at hs
    exact ae_of_ae_map (ContinuousMap.measurable_eval _).aemeasurable hs
  have hi : Integrable (G.read (origin (data H))) (S.law : Measure (Paths (data H).T)) := by
    refine (integrable_const (G.u (0,0))).congr ?_
    filter_upwards [hh] with z hz
    rw [read,hz]
    rfl
  exact integrableOn_univ.mp (G.event S (s := origin (data H)) (t := t) t.2.1
    MeasurableSet.univ hi).1

end Barrier

end Bergomi


end
end LSV.Calibration.V5
