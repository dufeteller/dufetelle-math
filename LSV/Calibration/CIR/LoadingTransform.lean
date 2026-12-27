/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingMoving

/-!
# CIR transition law at every positive date for the selected V5 path
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open LSV.Interval.Clock
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {U : V5.Potential (data F)}
  {E : V5.Directions (data F)} {B : V5.Bounds U E} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}

theorem backward_constant (hr : 0 < r) (ht : t ∈ Ioc 0 (data F).T) :
    backwardMean F S.law t r t = backwardMean F S.law t r 0 := by
  have hc : ContinuousOn (backwardMean F S.law t r) (Icc 0 t) := by
    intro x hx
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun s => ?_
      have hm : Measurable ((params F).phi t r s) := by unfold Parameters.phi cirPhi; fun_prop
      exact (hm.comp (Y_meas F s)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Y_nonneg S).mono fun z hz => (params F).phi_bound hr hs.2 (hz s)
    filter_upwards [(Y_nonneg S)] with z hz
    have hu := ((params F).backward t hr).continuous ((params F).backward t hr).f (by simp)
    have hv : ContinuousOn (fun s => (s,Y F s z)) (Icc 0 t) :=
      (continuous_id.prodMk (Y_continuous z)).continuousOn
    exact hu.comp hv (fun s hs => ⟨hs,hz s⟩) x hx
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope (backwardMean F S.law t r) (fun _ => 0)
    ht.1 hc (fun _ hu => backward_diagonal S hr ht.2 hu)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht.1.ne'))

theorem factor_transition (ht : t ∈ Ioc 0 (data F).T) :
    Transition (params F).ν ((params F).c t) ((params F).d t)
      ((μ : Measure (ℝ × ℝ)).map Prod.snd) ((S.ν t : Measure (ℝ × ℝ)).map Prod.snd) := by
  have hp (s : ℝ) : ∀ᵐ y ∂(S.ν s : Measure (ℝ × ℝ)).map Prod.snd, 0 ≤ y :=
    ae_map_iff measurable_snd.aemeasurable (by measurability) |>.mpr ((S.equation.lives s).mono fun _ hz => le_of_lt hz)
  refine ⟨(params F).positive,(params F).c_pos ht.1,exp_pos _,by rw [← S.equation.start];exact hp 0,hp _,fun r hr => ?_⟩
  have hk : Measurable (fun y => laplaceKernel ((params F).c t) (y*(params F).d t) (params F).ν r) := by
    unfold laplaceKernel
    fun_prop
  have hm : Measurable (fun y : ℝ => exp (-(y*r))) := by fun_prop
  have hv (s : ℝ) : Measurable ((params F).phi t r s) := by unfold Parameters.phi cirPhi; fun_prop
  have he := backward_constant S hr ht
  unfold backwardMean at he
  rw [factor_integral S (Ioc_subset_Icc_self ht) (hv t),
    factor_integral S (show (0:ℝ) ∈ Icc 0 (data F).T from ⟨le_rfl,F.pos.le⟩) (hv 0),S.equation.start] at he
  rw [laplace,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hk.aestronglyMeasurable]
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun z => by
      simp [Parameters.phi,cirPhi_initial,mul_comm])
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  unfold Parameters.phi
  rw [sub_zero]
  exact cirPhi_kernel _ _ _ _ _ _ (params F).hk hr.le ht.1.le


end Loading


end
end LSV.Calibration.CIR
