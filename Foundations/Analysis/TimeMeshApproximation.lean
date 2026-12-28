/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeMeshReconstruction
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Time interpolation through a Hilbert chart and density of uniform step rates. -/

open MeasureTheory Set Filter intervalIntegral LSV
open scoped ENNReal Topology

namespace DufetelleMath.Analysis

section Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The uniform time mesh is ordered and includes both endpoints. -/
theorem uniformTimeMesh_spec {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    let a := uniformTimeMesh hT n
    Monotone a ∧ a 0 = 0 ∧ a (n+1) = T := by
  let l : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  let r : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT⟩
  exact ⟨uniformIntervalSubdivision_monotone l r hT n,
    congrArg Subtype.val (uniformIntervalSubdivision_zero l r hT n),
    congrArg Subtype.val (uniformIntervalSubdivision_end l r hT n)⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem timeMeshAverageRate_congr_ae {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ)
    {u v : ℝ → E}
    (he : u =ᵐ[(volume : Measure ℝ).restrict (Ioc (a 0) (a n))] v) :
    timeMeshAverageRate a n u = timeMeshAverageRate a n v := by
  funext t
  unfold timeMeshAverageRate
  apply Finset.sum_congr rfl
  intro i hi
  suffices h : timeMeshCellAverage a u i = timeMeshCellAverage a v i by rw [h]
  unfold timeMeshCellAverage
  congr 1
  rw [intervalIntegral.integral_of_le (ha (Nat.le_succ i)), intervalIntegral.integral_of_le (ha (Nat.le_succ i))]
  exact integral_congr_ae (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc (ha (Nat.zero_le i)) (ha (Finset.mem_range.mp hi))) le_rfl) he)

omit [CompleteSpace F] [CompleteSpace E] in
theorem uniformTimeMeshAverageRate_congr_ae {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {u v : ℝ → E}
    (he : u =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] v) :
    timeMeshAverageRate (uniformTimeMesh hT n) (n+1) u =
      timeMeshAverageRate (uniformTimeMesh hT n) (n+1) v := by
  obtain ⟨ha, h₀, h₁⟩ := uniformTimeMesh_spec hT n
  exact timeMeshAverageRate_congr_ae ha (n+1) (by rw [h₀, h₁]; exact he)

theorem uniformTimeMeshAverageRate_map {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (J : E →L[ℝ] F) (u : Lp E 2 (volume.restrict (Ioc 0 T))) (t : ℝ) :
    timeMeshAverageRate (uniformTimeMesh hT n) (n+1) (fun r => J (u r)) t =
      J (timeMeshAverageRate (uniformTimeMesh hT n) (n+1) u t) := by
  obtain ⟨ha, h₀, h₁⟩ := uniformTimeMesh_spec hT n
  apply timeMeshAverageRate_map J ha (n+1) u _ t
  rw [h₀, h₁, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (Lp.memLp u).integrable (by norm_num)

/-- Restriction of the Bochner time primitive commutes with any bounded linear map. -/
theorem compLpL_timePrimitiveLp {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (J : E →L[ℝ] F) (a : ℝ) (q : Lp E 2 ν) :
    J.compLpL 2 ν (timePrimitiveLp a q) = timePrimitiveLp a (J.compLpL 2 ν q) := by
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL (timePrimitiveLp a q), timePrimitiveLp_coe a q,
    timePrimitiveLp_coe a (J.compLpL 2 ν q)] with t hJ hr hp
  rw [hJ, hr, hp]
  calc
    _ = ∫ s in a..t, J (q s) ∂ν :=
      (J.intervalIntegral_comp_comm ((Lp.memLp q).integrable (by norm_num)).intervalIntegrable).symm
    _ = _ := intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (J.coeFn_compLpL q).symm)

omit [CompleteSpace E] [CompleteSpace F] in
theorem compLpL_injective_of_injective {ν : Measure ℝ} (J : E →L[ℝ] F)
    (hJ : Function.Injective J) : Function.Injective (J.compLpL 2 ν) := by
  intro u v h
  have e : J.compLpL 2 ν u =ᵐ[ν] J.compLpL 2 ν v :=
    Filter.EventuallyEq.of_eq (congrArg (fun z : Lp F 2 ν => (z : ℝ → F)) h)
  exact Lp.ext (by
    filter_upwards [e, J.coeFn_compLpL u, J.coeFn_compLpL v] with t e₀ hu hv
    exact hJ (hu.symm.trans (e₀.trans hv)))

theorem timePrimitiveLp_eq_of_zeroTraceGraph_rate {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (J : E →L[ℝ] F) (hJ : Function.Injective J) (a : ℝ)
    (u : zeroTraceTimeGraph (μ := ν) J a) (q : Lp E 2 ν)
    (hq : J.compLpL 2 ν q = u.val.2) :
    timePrimitiveLp a q = u.val.1 := by
  apply compLpL_injective_of_injective J hJ
  rw [compLpL_timePrimitiveLp, hq]
  symm
  exact sub_eq_zero.mp u.prop

theorem uniformTimeMeshAverageRate_compLpL {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (J : E →L[ℝ] F) (q r : Lp E 2 (volume.restrict (Ioc 0 T)))
    (hr : r =ᵐ[volume.restrict (Ioc 0 T)] timeMeshAverageRate (uniformTimeMesh hT n) (n+1) q) :
    J.compLpL 2 _ r =ᵐ[volume.restrict (Ioc 0 T)]
      timeMeshAverageRate (uniformTimeMesh hT n) (n+1) (J.compLpL 2 _ q) := by
  rw [uniformTimeMeshAverageRate_congr_ae hT n (J.coeFn_compLpL q)]
  filter_upwards [J.coeFn_compLpL r, hr] with t ht hrt
  rw [ht, hrt, uniformTimeMeshAverageRate_map hT n J q]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace E] [CompleteSpace G] in
private theorem norm_le_chart {ν : Measure ℝ} (e : E ≃L[ℝ] G)
    (h₁ : ‖e.symm.toContinuousLinearMap‖ ≤ 1) (u : Lp E 2 ν) :
    ‖u‖ ≤ ‖e.toContinuousLinearMap.compLpL 2 ν u‖ := by
  let J := e.toContinuousLinearMap
  let K := e.symm.toContinuousLinearMap
  let R := K.compLpL 2 ν
  let z := J.compLpL 2 ν u
  have h : R z = u := by
    apply Lp.ext
    filter_upwards [K.coeFn_compLpL z, J.coeFn_compLpL u] with t ht hu
    change (R z) t = e.symm (z t) at ht
    change z t = e (u t) at hu
    rw [ht, hu, e.symm_apply_apply]
  calc
    ‖u‖ = ‖R z‖ := congrArg norm h.symm
    _ ≤ ‖z‖ := by simpa only [one_mul] using R.le_of_opNorm_le (K.norm_compLpL_le.trans h₁) z

/-- Transfer the value estimate to a normed space with a continuous Hilbert chart. -/
theorem norm_timePrimitiveLp_sub_timeMeshAverageRate_le_of_chart {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (e : E ≃L[ℝ] G) (h₁ : ‖e.symm.toContinuousLinearMap‖ ≤ 1)
    (q r : Lp E 2 (volume.restrict (Ioc 0 T)))
    (hr : r =ᵐ[volume.restrict (Ioc 0 T)] timeMeshAverageRate (uniformTimeMesh hT n) (n+1) q) :
    ‖timePrimitiveLp 0 q - timePrimitiveLp 0 r‖ ≤ T/((n : ℝ)+1) * (‖e.toContinuousLinearMap‖ * ‖q‖) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let J := e.toContinuousLinearMap
  calc
    _ ≤ ‖J.compLpL 2 ν (timePrimitiveLp 0 q - timePrimitiveLp 0 r)‖ := norm_le_chart e h₁ _
    _ = ‖timePrimitiveLp 0 (J.compLpL 2 ν q) - timePrimitiveLp 0 (J.compLpL 2 ν r)‖ := by
      rw [map_sub, compLpL_timePrimitiveLp, compLpL_timePrimitiveLp]
    _ ≤ T/((n : ℝ)+1) * ‖J.compLpL 2 ν q‖ :=
      norm_timePrimitiveLp_sub_timeMeshAverageRate_le hT n _ _ (uniformTimeMeshAverageRate_compLpL hT n J q r hr)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((J.compLpL 2 ν).le_opNorm q |>.trans
      (mul_le_mul_of_nonneg_right (J.norm_compLpL_le) (norm_nonneg q))) (by positivity)

/-- Transfer the derivative estimate to a normed space with a continuous Hilbert chart. -/
theorem norm_timeMeshAverageRate_error_le_of_chart {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (e : E ≃L[ℝ] G) (h₁ : ‖e.symm.toContinuousLinearMap‖ ≤ 1)
    (v₀ : E) (g q r : Lp E 2 (volume.restrict (Ioc 0 T)))
    (hq : q =ᵐ[volume.restrict (Ioc 0 T)] fun t => v₀ + ∫ s in (0 : ℝ)..t, g s ∂(volume.restrict (Ioc 0 T)))
    (hr : r =ᵐ[volume.restrict (Ioc 0 T)] timeMeshAverageRate (uniformTimeMesh hT n) (n+1) q) :
    ‖q-r‖ ≤ T/((n : ℝ)+1) * (‖e.toContinuousLinearMap‖ * ‖g‖) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let J := e.toContinuousLinearMap
  let Q := J.compLpL 2 ν q
  let D := J.compLpL 2 ν g
  let R := J.compLpL 2 ν r
  have hQ : Q =ᵐ[ν] fun t => J v₀ + ∫ s in (0 : ℝ)..t, D s ∂ν := by
    filter_upwards [J.coeFn_compLpL q,hq] with t ht hqt
    change Q t = J (q t) at ht
    rw [ht,hqt,map_add]
    congr 1
    rw [← J.intervalIntegral_comp_comm ((Lp.memLp g).integrable (by norm_num)).intervalIntegrable]
    exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (J.coeFn_compLpL g).symm)
  have hR := uniformTimeMeshAverageRate_compLpL hT n J q r hr
  have hQ' : Q =ᵐ[ν] fun t => J v₀ + ∫ s in (0 : ℝ)..t, D s := by
    filter_upwards [hQ, ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t ht hm
    rw [ht, intervalIntegral.integral_of_le hm.1.le, intervalIntegral.integral_of_le hm.1.le]
    rw [show ν.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) from
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hm.2)]
  rw [uniformTimeMeshAverageRate_congr_ae hT n hQ'] at hR
  calc
    _ ≤ ‖J.compLpL 2 ν (q-r)‖ := norm_le_chart e h₁ _
    _ = ‖Q-R‖ := by rw [map_sub]
    _ ≤ T/((n : ℝ)+1) * ‖D‖ := norm_timeMeshAverageRate_error_le hT n (J v₀) D Q R hQ hR
    _ ≤ _ := mul_le_mul_of_nonneg_left ((J.compLpL 2 ν).le_opNorm g |>.trans
      (mul_le_mul_of_nonneg_right (J.norm_compLpL_le) (norm_nonneg g))) (by positivity)

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable abbrev timeMeasure (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

/-- A uniform cell has width exactly the time horizon divided by the number of cells. -/
theorem uniformTimeMesh_cell_width {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (j : Fin (n+1)) :
    uniformTimeMesh hT n (j.val+1) - uniformTimeMesh hT n j = T/((n : ℝ)+1) := by
  let l : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  let r : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT⟩
  have a₀ := LSV.uniformIntervalSubdivision_value l r hT n j (Nat.le_of_lt j.isLt)
  have a₁ := LSV.uniformIntervalSubdivision_value l r hT n (j.val+1) j.isLt
  change uniformTimeMesh hT n (j.val+1) - uniformTimeMesh hT n j = _
  change uniformTimeMesh hT n j = (0 : ℝ) + (j.val : ℝ) * ((T-0)/((n : ℝ)+1)) at a₀
  change uniformTimeMesh hT n (j.val+1) =
    (0 : ℝ) + ((j.val+1 : ℕ) : ℝ) * ((T-0)/((n : ℝ)+1)) at a₁
  rw [a₀,a₁,Nat.cast_add,Nat.cast_one]
  ring

/-- Sampling a bounded continuous rate at the left endpoint of each
uniform time cell converges in the Bochner norm. -/
theorem tendsto_timeMeshStepRate_sample {T : ℝ} (hT : 0 ≤ T) (f : BoundedContinuousFunction ℝ E) :
    Tendsto (fun n : ℕ => timeMeshStepRate (μ := timeMeasure T) (uniformTimeMesh hT n) (n+1)
      (fun j : Fin (n+1) => f (uniformTimeMesh hT n j)))
      atTop (𝓝 (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ f)) := by
  let ν := timeMeasure T
  let F : Lp E 2 ν := BoundedContinuousFunction.toLp 2 ν ℝ f
  let C := ((measureUnivNNReal ν : ℝ) ^ (1 / (2 : ℝ)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let b := ε/(2*(1+C))
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) T) f.continuous.continuousOn) b hb
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  refine ⟨m, fun n hn => ?_⟩
  have hsmall : T/((n : ℝ)+1) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)+1)]
    have hn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    have ha := (div_lt_iff₀ hδ).mp hm
    nlinarith
  let a := uniformTimeMesh hT n
  obtain ⟨ha,h₀,h₁⟩ := uniformTimeMesh_spec hT n
  change Monotone a at ha
  change a 0 = 0 at h₀
  change a (n+1) = T at h₁
  let c (j : Fin (n+1)) : E := f (a j)
  let r := timeMeshStepRate (μ := ν) a (n+1) c
  have haeb : ∀ᵐ t ∂ν, ‖(r-F) t‖ ≤ b := by
    filter_upwards [Lp.coeFn_sub r F, timeMeshStepRate_ae_of_mem (μ := ν) ha c,
      BoundedContinuousFunction.coeFn_toLp 2 ν ℝ f,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t hs ht hF hm'
    have hmem : t ∈ Ioc (a 0) (a (n+1)) := by rwa [h₀,h₁]
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n+1) a hmem)
    let j : Fin (n+1) := ⟨i, Finset.mem_range.mp hi⟩
    have hj : a i ∈ Icc (0 : ℝ) T := by
      constructor
      · rw [← h₀]
        exact ha (Nat.zero_le i)
      · rw [← h₁]
        exact ha j.isLt.le
    have hd : dist (a i) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hit.1.le), neg_sub]
      have hW : a (i+1) - a i = T/((n : ℝ)+1) := uniformTimeMesh_cell_width hT n j
      exact (sub_le_sub_right hit.2 (a i)).trans_lt (hW ▸ hsmall)
    change (r-F) t = r t - F t at hs
    change F t = f t at hF
    have htr : r t = f (a i) := ht j hit
    rw [hs,htr,hF]
    exact le_of_lt (by simpa only [dist_eq_norm] using hclose _ hj _ (Ioc_subset_Icc_self hm') hd)
  have hnorm : ‖r - F‖ ≤ b*C := by
    have h := Lp.norm_le_of_ae_bound hb.le haeb
    simpa only [C, ENNReal.toReal_ofNat, one_div, mul_comm] using h
  have hbC : b*C < ε := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2*(1+C))]
    nlinarith
  exact (show dist r F < ε by rw [dist_eq_norm]; exact hnorm.trans_lt hbC)

/-- Every Bochner rate can be approximated by uniform step rates at all
sufficiently fine mesh sizes. -/
theorem eventually_exists_timeMeshStepRate_dist_lt {T : ℝ} (hT : 0 ≤ T) (q : Lp E 2 (timeMeasure T))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Fin (n+1) → E,
      dist (timeMeshStepRate (μ := timeMeasure T) (uniformTimeMesh hT n) (n+1) c) q < ε := by
  let F := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ (E := E)
  have hF : DenseRange F := BoundedContinuousFunction.toLp_denseRange E (p := 2) (timeMeasure T) ℝ (by norm_num)
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp hF q (ε/2) (by positivity)
  have ht := Metric.tendsto_nhds.mp (tendsto_timeMeshStepRate_sample hT f) (ε/2) (by positivity)
  filter_upwards [ht] with n hn
  refine ⟨fun j => f (uniformTimeMesh hT n j), (dist_triangle _ (F f) _).trans_lt ?_⟩
  exact (add_lt_add hn (by simpa only [dist_comm] using hf)).trans_eq (by ring)

end DufetelleMath.Analysis
