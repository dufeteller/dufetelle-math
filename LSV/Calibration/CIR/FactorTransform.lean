/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorMoving

/-!
# The factor marginal of every selected weak solution has the CIR transform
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

open FactorProbe HestonPreparation
variable {h} {r s t : ℝ}
namespace WeakSolution
variable (W : h.WeakSolution L)


include W in
theorem backward_constant (hφ : V5.Tests.Core φ) (hr : 0 < r) (ht : t ∈ Ioc 0 D.T) :
    backwardMean D P L t r t = backwardMean D P L t r 0 := by
  have hc : ContinuousOn (backwardMean D P L t r) (Icc 0 t) := by
    intro x hx
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun s => ?_
      have hm : Measurable (P.phi t r s) := by unfold Parameters.phi cirPhi; fun_prop
      exact (hm.comp (Y_meas D s)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact W.Y_nonneg.mono fun z hz => P.phi_bound hr hs.2 (hz s)
    filter_upwards [W.Y_nonneg] with z hz
    have hu := (P.backward t hr).continuous (P.backward t hr).f (by simp)
    have hv : ContinuousOn (fun s => (s,Y D s z)) (Icc 0 t) :=
      (continuous_id.prodMk (Y_continuous z)).continuousOn
    exact hu.comp hv (fun s hs => ⟨hs,hz s⟩) x hx
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope (backwardMean D P L t r) (fun _ => 0)
    ht.1 hc (fun _ hu => W.backward_diagonal hφ hr ht.2 hu)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht.1.ne'))

include W in
theorem factor_transition (hφ : V5.Tests.Core φ) (ht : t ∈ Ioc 0 D.T) :
    Transition P.ν (P.c t) (P.d t)
      ((μ : Measure (ℝ × ℝ)).map Prod.snd) ((h.ν t : Measure (ℝ × ℝ)).map Prod.snd) := by
  have hp (s : ℝ) : ∀ᵐ y ∂(h.ν s : Measure (ℝ × ℝ)).map Prod.snd, 0 ≤ y :=
    ae_map_iff measurable_snd.aemeasurable (by measurability) |>.mpr (h.lives s)
  refine ⟨P.positive,P.c_pos ht.1,exp_pos _,by rw [← h.start];exact hp 0,hp _,fun r hr => ?_⟩
  have hk : Measurable (fun y => laplaceKernel (P.c t) (y*P.d t) P.ν r) := by
    unfold laplaceKernel
    fun_prop
  have hm : Measurable (fun y : ℝ => exp (-(y*r))) := by fun_prop
  have hv (s : ℝ) : Measurable (P.phi t r s) := by unfold Parameters.phi cirPhi; fun_prop
  have he := W.backward_constant hφ hr ht
  unfold backwardMean at he
  rw [W.factor_integral (Ioc_subset_Icc_self ht) (hv t),
    W.factor_integral (show (0:ℝ) ∈ Icc 0 D.T from ⟨le_rfl,D.pos.le⟩) (hv 0),h.start] at he
  rw [laplace,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hk.aestronglyMeasurable]
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun z => by
      simp [Parameters.phi,cirPhi_initial,mul_comm])
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  unfold Parameters.phi
  rw [sub_zero]
  exact cirPhi_kernel _ _ _ _ _ _ P.hk hr.le ht.1.le

end WeakSolution
end Limit

end Sequence

end
end LSV.Calibration.CIR
