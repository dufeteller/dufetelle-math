/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerPrimitive
import Foundations.Analysis.TimePrimitiveLp
import LSV.StrongExistence.EnergyNegativeSobolev
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The Bochner energy graph of the periodic parabolic equation. -/

open MeasureTheory Set LSV intervalIntegral
open scoped InnerProductSpace Topology

namespace DufetelleMath.MathematicalFinance

/-- The periodic H¹ value coordinate, identified as a functional on H¹
through the real L² pairing. -/
noncomputable def periodicSobolevMass (Lx Ly : ℝ) :
    periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let p := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  ((ContinuousLinearMap.compL ℝ H E ℝ).flip p).comp ((innerSL ℝ).comp p)

/-- The weak value pairing is the L² inner product of the value coordinates. -/
theorem periodicSobolevMass_apply {Lx Ly : ℝ} (g v : periodicSobolevH1 Lx Ly) :
    periodicSobolevMass Lx Ly g v = ⟪g.val.1,v.val.1⟫_ℝ := rfl

/-- Zero trace is imposed in the periodic H⁻¹ dual by the Bochner primitive
of the time derivative of the H¹ value field. -/
noncomputable def periodicEnergyGraph (Lx Ly T : ℝ) :
    Submodule ℝ (Lp (periodicSobolevH1 Lx Ly) 2 (volume.restrict (Ioc 0 T)) ×
      Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T))) :=
  Analysis.zeroTraceTimeGraph (H := periodicSobolevH1 Lx Ly) (E := periodicSobolevHminusOne Lx Ly)
    (μ := volume.restrict (Ioc 0 T)) (periodicSobolevMass Lx Ly) 0

/-- The zero-trace periodic energy graph is complete in the product norm. -/
theorem completeSpace_periodicEnergyGraph (Lx Ly T : ℝ) : CompleteSpace (periodicEnergyGraph Lx Ly T) := by
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let μ := volume.restrict (Ioc 0 T)
  let cH : CompleteSpace H :=
    (Submodule.isClosed_topologicalClosure (R := ℝ) (M := E × E × E) _).completeSpace_coe
  let cV : CompleteSpace V := inferInstanceAs (CompleteSpace (H →L[ℝ] ℝ))
  unfold periodicEnergyGraph
  exact @Analysis.completeSpace_zeroTraceTimeGraph V
    (inferInstanceAs (NormedAddCommGroup (H →L[ℝ] ℝ)))
    (inferInstanceAs (NormedSpace ℝ (H →L[ℝ] ℝ))) μ inferInstance inferInstance H inferInstance
    inferInstance cH cV (periodicSobolevMass Lx Ly) 0

/-- On the zero-trace graph, add the spatial form to the time derivative. -/
noncomputable def periodicEnergyOperator {Lx Ly T : ℝ}
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly) :
    periodicEnergyGraph Lx Ly T →L[ℝ] Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T)) :=
  let μ := volume.restrict (Ioc 0 T)
  let G := Lp (periodicSobolevH1 Lx Ly) 2 μ
  let V := Lp (periodicSobolevHminusOne Lx Ly) 2 μ
  ((A.compLpL 2 μ).comp (ContinuousLinearMap.fst ℝ G V) +
    ContinuousLinearMap.snd ℝ G V).comp (periodicEnergyGraph Lx Ly T).subtypeL

set_option maxHeartbeats 1500000 in
/-- The integrated weak equation represents its source exactly as the
image of the energy graph operator. -/
theorem exists_periodicEnergyOperator_preimage {Lx Ly T : ℝ}
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)
    (F : Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T)))
    (u : ℝ → PeriodicRectangleL2 Lx Ly) (g : ℝ → periodicSobolevH1 Lx Ly)
    (ig : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (eg : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (g s).val.1 = u s)
    (iw : MemLp (fun s => F s - A (g s)) 2 (volume.restrict (Ioc 0 T)))
    (weak : ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
      ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (F s - A (g s)) v) :
    ∃ G : periodicEnergyGraph Lx Ly T, periodicEnergyOperator A G = F := by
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
  refine ⟨⟨(U,W),constraint⟩,?_⟩
  change A.compLpL 2 μ U + W = F
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A.compLpL 2 μ U) W,A.coeFn_compLpL U,eU,eW] with t hadd ha hu hw
  rw [hadd]
  change (A.compLpL 2 μ U) t + W t = F t
  rw [ha,hu,hw]
  exact add_sub_cancel _ _

set_option maxHeartbeats 2500000 in
/-- A fixed nonnegative form with no null vector of zero value has trivial
kernel in the zero-trace Bochner energy graph. -/
theorem periodicEnergyOperator_injective_of_form {Lx Ly T : ℝ} (hT : 0 ≤ T)
    (A : periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly)
    (hA : ∀ v, 0 ≤ A v v)
    (hAk : ∀ v : periodicSobolevH1 Lx Ly, v.val.1 = 0 → A v v = 0 → v = 0) :
    Function.Injective (periodicEnergyOperator (T := T) A) := by
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let μ := volume.restrict (Ioc 0 T)
  let _ : CompleteSpace H :=
    (Submodule.isClosed_topologicalClosure (R := ℝ) (M := E × E × E) _).completeSpace_coe
  let _ : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (H →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (H →L[ℝ] ℝ))
  let _ : CompleteSpace V := inferInstanceAs (CompleteSpace (H →L[ℝ] ℝ))
  let P := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let B := periodicEnergyOperator (T := T) A
  have kernel (Z : periodicEnergyGraph Lx Ly T) (hZ : B Z = 0) : Z = 0 := by
    let U : Lp H 2 μ := Z.val.1
    let W : Lp V 2 μ := Z.val.2
    have wEq : W = -(A.compLpL 2 μ U) := by
      change A.compLpL 2 μ U + W = 0 at hZ
      exact eq_neg_of_add_eq_zero_right hZ
    have wAE : W =ᵐ[μ] fun s => -A (U s) := by
      rw [wEq]
      filter_upwards [Lp.coeFn_neg (A.compLpL 2 μ U), A.coeFn_compLpL U] with s hneg hA'
      change (-(A.compLpL 2 μ U)) s = -A (U s)
      rw [hneg]
      exact congrArg Neg.neg hA'
    have uI : IntervalIntegrable (fun s => U s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ((Lp.memLp U).integrable (by norm_num))
    have iSub {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s => U s) volume 0 t := by
      refine uI.mono_set ?_
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    let G (t : ℝ) : H := ∫ s in 0..t, U s
    have graphAE : ∀ᵐ t ∂μ, periodicSobolevMass Lx Ly (U t) = - A (G t) := by
      have Hgraph := (Analysis.mem_zeroTraceTimeGraph (H := H) (E := V)
        (periodicSobolevMass Lx Ly) 0 U W).1 Z.property
      filter_upwards [Hgraph,ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t he ht
      have ht' := Ioc_subset_Icc_self ht
      rw [he]
      calc
        _ = ∫ s in 0..t, -A (U s) := by
          rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
            Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]
          exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) wAE)
        _ = _ := by
          rw [intervalIntegral.integral_neg, ← A.intervalIntegral_comp_comm (iSub ht')]
    have pgZero (t : ℝ) (ht : t ∈ Icc 0 T) : P (G t) = 0 := by
      have iP : IntervalIntegrable (fun s => P (U s)) volume 0 t :=
        intervalIntegrable_iff.mpr (P.integrable_comp (iSub ht).def')
      have q := Analysis.bochner_primitive_norm_sq ht.1 iP
      have pG {s : ℝ} (hs : s ∈ Icc 0 T) : (∫ r in 0..s, P (U r)) = P (G s) :=
        P.intervalIntegral_comp_comm (iSub hs)
      rw [pG ht] at q
      have hnonpos : ‖P (G t)‖ ^ 2 ≤ 0 := by
        rw [q, intervalIntegral.integral_of_le ht.1]
        apply MeasureTheory.integral_nonpos_of_ae
        have hsgraph : ∀ᵐ s ∂volume.restrict (Ioc 0 t), periodicSobolevMass Lx Ly (U s) = -A (G s) :=
          ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) graphAE
        filter_upwards [hsgraph, ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s he hs
        rw [pG ⟨hs.1.le,hs.2.trans ht.2⟩, real_inner_comm]
        change 2 * periodicSobolevMass Lx Ly (U s) (G s) ≤ 0
        rw [he,neg_apply]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (hA _))
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P (G t))])
    have Gzero : G =ᵐ[μ] fun _ => 0 := by
      filter_upwards [graphAE, ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t he ht
      have hz := pgZero t (Ioc_subset_Icc_self ht)
      have hp : (G t).val.1 = 0 := hz
      have hpair := congrArg (fun z : V => z (G t)) he
      rw [periodicSobolevMass_apply, hp,inner_zero_right,neg_apply,zero_eq_neg] at hpair
      exact hAk _ hp hpair
    have uZero : U = 0 := by
      apply Lp.ext
      have Gzero' : G =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
        rwa [restrict_Ioo_eq_restrict_Ioc]
      have cG : ContinuousOn G (Icc 0 T) := by
        rw [← uIcc_of_le hT]
        exact intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (by finiteness)).mp uI)
      have eG : EqOn G (fun _ => 0) (Ioo 0 T) :=
        Measure.eqOn_Ioo_of_ae_eq volume Gzero' (cG.mono Ioo_subset_Icc_self) continuousOn_const
      change ∀ᵐ t ∂volume.restrict (Ioc 0 T), U t = (0 : Lp H 2 μ) t
      rw [← restrict_Ioo_eq_restrict_Ioc]
      have zeroAE : ((0 : Lp H 2 μ) : ℝ → H) =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 :=
        ae_mono (Measure.restrict_mono_set volume Ioo_subset_Ioc_self) (Lp.coeFn_zero H 2 μ)
      filter_upwards [zeroAE,
        ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) T) measurableSet_Ioo,
        ae_restrict_of_ae (s := Ioo (0 : ℝ) T) uI.ae_hasDerivAt_integral] with t h0 ht hd
      have e : G =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact eG hs
      have hd' : HasDerivAt G (U t) t := hd (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht) 0 left_mem_uIcc
      rw [h0]
      exact hd'.unique ((hasDerivAt_const t (0 : H)).congr_of_eventuallyEq e)
    have wZero : W = 0 := by rw [wEq,uZero,map_zero,neg_zero]
    exact Subtype.ext (Prod.ext uZero wZero)
  intro x y he
  have hxy : B x = B y := he
  have hz : B (x - y) = 0 := (map_sub B x y).trans (sub_eq_zero.mpr hxy)
  exact sub_eq_zero.mp (kernel (x - y) hz)

end DufetelleMath.MathematicalFinance
