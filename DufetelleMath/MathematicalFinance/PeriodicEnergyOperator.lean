import Foundations.Analysis.TimePrimitiveLp
import LSV.StrongExistence.EnergyNegativeSobolev

/-! The Bochner energy graph of the periodic parabolic equation. -/

open MeasureTheory Set LSV intervalIntegral
open scoped InnerProductSpace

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

end DufetelleMath.MathematicalFinance
