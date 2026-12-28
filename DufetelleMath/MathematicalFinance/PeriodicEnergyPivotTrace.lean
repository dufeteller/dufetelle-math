/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicDiffusionEnergyGraph
import Foundations.Analysis.BoundedZeroTrace

/-! The continuous pivot trace of the periodic weak energy graph. -/

open MeasureTheory Set intervalIntegral LSV
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev L₂ (x y : ℝ) := PeriodicRectangleL2 x y

set_option maxHeartbeats 1500000 in
/-- The weak solution embeds into the energy graph with its original value
and rate, and the graph operator recovers its source. -/
private theorem exists_periodicEnergyOperator_preimage_with_coordinates {Lx Ly T : ℝ}
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)
    (F : Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T)))
    (u : ℝ → PeriodicRectangleL2 Lx Ly) (g : ℝ → periodicSobolevH1 Lx Ly)
    (ig : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (eg : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g s).val.1 = u s)
    (iw : MemLp (fun s => F s - A (g s)) 2 (volume.restrict (Ioc 0 T)))
    (weak : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (F s - A (g s)) v) :
    ∃ G : periodicEnergyGraph Lx Ly T, periodicEnergyOperator A G = F ∧
      G.val.1 = ig.toLp g ∧ G.val.2 = iw.toLp (fun s => F s - A (g s)) := by
  let μ := volume.restrict (Ioc 0 T)
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V :=
    inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V :=
    inferInstanceAs (NormedSpace ℝ (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let w (s : ℝ) := F s - A (g s)
  let U := ig.toLp g
  let W := iw.toLp w
  have eU : U =ᵐ[μ] g := MemLp.coeFn_toLp ig
  have eW : W =ᵐ[μ] w := MemLp.coeFn_toLp iw
  have constraint : (U,W) ∈ periodicEnergyGraph Lx Ly T := by
    apply (Analysis.mem_zeroTraceTimeGraph (H := periodicSobolevH1 Lx Ly)
      (E := periodicSobolevHminusOne Lx Ly) (periodicSobolevMass Lx Ly) 0 U W).2
    filter_upwards [eU,eg,ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t hu hg ht
    have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    ext v
    let ev : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have mW : MemLp (fun s => (W s : V)) 2 μ := Lp.memLp W
    have iW : Integrable (fun s => (W s : V)) μ := mW.integrable (by norm_num)
    change periodicSobolevMass Lx Ly (U t) v = ev (∫ s in 0..t, W s ∂μ)
    have e := ev.intervalIntegral_comp_comm (a := 0) (b := t) iW.intervalIntegrable
    rw [← e, hu, periodicSobolevMass_apply, hg,
      real_inner_comm, weak t htI v]
    rw [intervalIntegral.integral_of_le htI.1, intervalIntegral.integral_of_le htI.1]
    change (∫ s, w s v ∂volume.restrict (Ioc 0 t)) = ∫ s, W s v ∂μ.restrict (Ioc 0 t)
    have em : μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) :=
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    rw [em]
    have hW : W =ᵐ[volume.restrict (Ioc 0 t)] w :=
      ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) eW
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hW] with s hs
    rw [hs]
  refine ⟨⟨(U,W),constraint⟩,?_,rfl,rfl⟩
  change A.compLpL 2 μ U + W = F
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A.compLpL 2 μ U) W,A.coeFn_compLpL U,eU,eW] with t hadd ha hu hw
  rw [hadd]
  change (A.compLpL 2 μ U) t + W t = F t
  rw [ha,hu,hw]
  exact add_sub_cancel _ _

private abbrev I (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev X (x y T : ℝ) := periodicEnergyGraph x y T
private abbrev Y (x y T : ℝ) := ↥(Lp (periodicSobolevHminusOne x y) 2 (I T))

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every energy trajectory has a continuous version in the pivot `L²`.
Use the constant diffusion inverse on its image to identify this version. -/
theorem exists_periodicEnergyGraph_continuous_trace {x y T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T) (u : X x y T) :
    ∃ v : ℝ → L₂ x y, ContinuousOn v (Icc 0 T) ∧ v 0 = 0 ∧
      v =ᵐ[I T] (fun t => (u.val.1 t).val.1) := by
  let A := periodicConstantDiffusionForm x y 1 0 0
  let F : Y x y T := periodicEnergyOperator A u
  have iF : MemLp (fun s => F s) 2 (I T) := Lp.memLp F
  obtain ⟨v, g, hvc, hv0, hg, hv, hi, he⟩ :=
    exists_periodic_diffusion_energy hx hy hT 1 0 zero_lt_one (fun s => F s) iF
  obtain ⟨z, hz, hzv, _⟩ := exists_periodicEnergyOperator_preimage_with_coordinates A F v g hg hv hi he
  have hzu : z = u := (periodic_diffusionEnergyOperator_bijective hx hy hT 1 0 zero_lt_one).1 hz
  refine ⟨v, hvc, hv0, ?_⟩
  rw [← hzu, hzv]
  filter_upwards [hv, MemLp.coeFn_toLp hg] with t hvt hgt
  exact hvt.symm.trans (congrArg (fun w : periodicSobolevH1 x y => w.val.1) hgt.symm)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- The continuous energy trace is a bounded linear map from the whole
zero-trace Bochner graph to the continuous pivot-valued trajectories. -/
theorem exists_periodicEnergyGraph_bounded_trace {x y T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T) :
    ∃ tr : X x y T →L[ℝ] C(↥(Icc 0 T), L₂ x y),
      ∀ u, tr u ⟨0, left_mem_Icc.mpr hT⟩ = 0 ∧
        (fun t => tr u (Analysis.clampTimeInterval hT t)) =ᵐ[I T]
          (fun t => (u.val.1 t).val.1) := by
  let H := periodicSobolevH1 x y
  let E := L₂ x y
  let _ : CompleteSpace (X x y T) := completeSpace_periodicEnergyGraph x y T
  let value := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let fst := ContinuousLinearMap.fst ℝ (Lp H 2 (I T)) (Y x y T)
  let R := (value.compLpL 2 (I T)).comp (fst.comp (X x y T).subtypeL)
  have he (u : X x y T) : R u =ᵐ[I T] fun t => (u.val.1 t).val.1 :=
    value.coeFn_compLpL u.val.1
  have ht (u : X x y T) : ∃ f : C(↥(Icc 0 T), E), f ⟨0, left_mem_Icc.mpr hT⟩ = 0 ∧
      (fun t => f (Analysis.clampTimeInterval hT t)) =ᵐ[I T] R u := by
    let h := @exists_periodicEnergyGraph_continuous_trace x y T hx hy hT u
    let v := h.choose
    let f : C(↥(Icc 0 T), E) := ⟨fun t => v t.val,
      continuousOn_iff_continuous_domRestrict.mp h.choose_spec.1⟩
    refine ⟨f, h.choose_spec.2.1, ?_⟩
    filter_upwards [h.choose_spec.2.2, he u, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc]
      with t hvt hru ht
    have hclamp : Analysis.clampTimeInterval hT t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
      Analysis.clampTimeInterval_apply_of_mem hT (Ioc_subset_Icc_self ht)
    calc
      f (Analysis.clampTimeInterval hT t) = f ⟨t, Ioc_subset_Icc_self ht⟩ := congrArg f hclamp
      _ = v t := rfl
      _ = R u t := hvt.trans hru.symm
  have hBound := @Analysis.exists_bounded_zeroTrace_of_continuous_representatives (X x y T) E
    (inferInstanceAs (NormedAddCommGroup (X x y T))) (inferInstanceAs (NormedSpace ℝ (X x y T)))
    (inferInstanceAs (CompleteSpace (X x y T))) (inferInstanceAs (NormedAddCommGroup E))
    (inferInstanceAs (NormedSpace ℝ E)) (inferInstanceAs (CompleteSpace E)) T hT R ht
  obtain ⟨B, hB⟩ := hBound
  refine ⟨B, fun u => ⟨(hB u).1, ?_⟩⟩
  filter_upwards [(hB u).2, he u] with t hBt het
  exact hBt.trans het

/-- Evaluation of the graph's continuous pivot representative at the terminal time. -/
def periodicEnergyTerminalTrace {x y T : ℝ} (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T) :
    X x y T →L[ℝ] L₂ x y :=
  (ContinuousMap.evalCLM ℝ (⟨T, right_mem_Icc.mpr hT⟩ : ↥(Icc 0 T))).comp
    (exists_periodicEnergyGraph_bounded_trace hx hy hT).choose

end
end DufetelleMath.MathematicalFinance
