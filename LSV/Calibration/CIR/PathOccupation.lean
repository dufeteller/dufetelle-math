/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PathLaw
import LSV.Calibration.V5.StochasticEquation

/-!
# Nonnegative paths and zero occupation of the degenerate edge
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


namespace PathLaw
variable {h} (W₀ : h.PathLaw L)
include W₀

theorem lives (t : Icc (0:ℝ) D.T) :
    ∀ᵐ z ∂(L : Measure (Paths D.T)), 0 ≤ (z t).2 := by
  apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    (measurable_snd (measurableSet_Ici (a := 0)))).mp
  rw [W₀.marginal]
  exact h.lives _

theorem nonnegative :
    ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t, 0 ≤ (z t).2 := by
  let : Nonempty (Icc (0:ℝ) D.T) := ⟨⟨0,le_rfl,D.pos.le⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) D.T)
  filter_upwards [ae_all_iff.mpr (fun n => W₀.lives (v n))] with z hz t
  have hc : IsClosed {s | 0 ≤ (z s).2} :=
    isClosed_le continuous_const z.continuous.snd
  have hs : range v ⊆ {s | 0 ≤ (z s).2} := range_subset_iff.mpr hz
  exact closure_minimal hs hc (hv t)

theorem occupation :
    ((D.model P).clock.prod (L : Measure (Paths D.T))).map (V5.Equation.PathLaw.sample (D.data P)) = (D.model P).occupation h.p := by
  let K := (Kernel.const ℝ (volume : Measure (ℝ × ℝ))).withDensity
    (fun t z => ENNReal.ofReal ((D.model P).extended h.p (t,z)))
  have hm : Measurable (Function.uncurry (fun t z => ENNReal.ofReal ((D.model P).extended h.p (t,z)))) :=
    ((D.model P).extended_measurable h.measurable).ennreal_ofReal
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : narrowContinuousKernel (planarPathMarginal D.T D.pos.le L)
      (planarPathMarginal_continuous D.T D.pos.le L) =ᵐ[compactTimeMeasure D.T] K := by
    filter_upwards [h.slices,ae_restrict_mem measurableSet_Icc] with t ht ht'
    change (planarPathMarginal D.T D.pos.le L (⟨t,ht'⟩ : Icc (0:ℝ) D.T).val :
      Measure (ℝ × ℝ)) = K t
    unfold K
    rw [planarPathMarginal_of_mem,ProbabilityMeasure.toMeasure_map,W₀.marginal,
      Kernel.withDensity_apply _ hm t]
    exact ht.trans ((D.model P).sliceLaw_extended h.p t)
  refine (planarPathOccupation_eq_map D.T D.pos.le L).symm.trans ?_
  rw [Measure.compProd_congr he]
  unfold K
  rw [Measure.compProd_withDensity hm,Measure.compProd_const,(D.model P).occupation_extended h.measurable]
  rfl

theorem pull_integrable {g : Point → ℝ} (hm : Measurable g)
    (hi : Integrable g ((D.model P).occupation h.p)) :
    Integrable (g ∘ V5.Equation.PathLaw.sample (D.data P)) ((D.model P).clock.prod (L : Measure (Paths D.T))) := by
  rw [← W₀.occupation] at hi
  exact (integrable_map_measure hm.aestronglyMeasurable (V5.Equation.PathLaw.sample_measurable (D.data P)).aemeasurable).mp hi


theorem positive_ae :
    ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ᵐ s ∂(D.model P).clock,
      0 < (z (scalarTimeClamp D.T D.pos.le s)).2 := by
  have hh : ∀ᵐ w ∂(D.model P).occupation h.p, 0 < w.2.2 :=
    ((D.model P).occupation_domain h.p).mono fun _ hz => hz.2
  rw [← W₀.occupation] at hh
  have ha := (ae_map_iff (V5.Equation.PathLaw.sample_measurable (D.data P)).aemeasurable
    ((measurable_snd.comp measurable_snd) (measurableSet_Ioi (a := 0)))).mp hh
  have hs : MeasurePreserving Prod.swap ((L : Measure (Paths D.T)).prod (D.model P).clock)
      ((D.model P).clock.prod (L : Measure (Paths D.T))) := Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae ha)

end PathLaw

end Limit

end Sequence

end
end LSV.Calibration.CIR
