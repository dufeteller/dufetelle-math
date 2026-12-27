/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.UniformIntervalSubdivision
import LSV.CharacteristicIteration
import LSV.ScalarPathBracketTime
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted deterministic subdivisions for a clock with an integrable density. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

/-- The expected left-endpoint sums of an absolutely continuous clock
converge to the product integral against its density. -/
private theorem tendsto_clock_density_sums_aux
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (R : ℝ)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ R) :
    let τ := uniformIntervalSubdivision s t hst
    let A := fun (t : Icc (0 : ℝ) T) ω => ∫ r in Ioc 0 t.val, q r ω
    (Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω *
      (A (τ n (k+1)) ω - A (τ n k) ω) ∂μ) atTop
      (𝓝 (∫ w : Ω × ℝ, G (scalarTimeClamp T hT w.2) w.1 * q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val))))) ∧
    (Tendsto (fun n => ∫ ω, |(∑ k ∈ Finset.range (n+1), G (τ n k) ω *
      (A (τ n (k+1)) ω - A (τ n k) ω)) -
      (∫ r in Ioc s.val t.val, G (scalarTimeClamp T hT r) ω*q r ω)| ∂μ) atTop (𝓝 0)) := by
  intro τ A
  let ν := μ.prod (volume.restrict (Ioc s.val t.val))
  let C := fun n k => Ioc (τ n k).val (τ n (k+1)).val
  let F := fun (n : ℕ) (w : Ω × ℝ) => ∑ k ∈ Finset.range (n+1),
    (C n k).indicator (fun _ => G (τ n k) w.1) w.2
  let W := fun (w : Ω × ℝ) => G (scalarTimeClamp T hT w.2) w.1
  let Q := fun (w : Ω × ℝ) => q w.2 w.1
  have hτ (n : ℕ) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hmono (n : ℕ) : Monotone (fun k => (τ n k).val) := fun i j h => hτ n h
  have hCsub (n k : ℕ) (hk : k < n+1) : C n k ⊆ Ioc s.val t.val := by
    apply Ioc_subset_Ioc
    · simpa only [τ, uniformIntervalSubdivision_zero] using hmono n (Nat.zero_le k)
    · simpa only [τ, uniformIntervalSubdivision_end] using hmono n (Nat.succ_le_of_lt hk)
  have hcover (n : ℕ) (r : ℝ) (hr : r ∈ Ioc s.val t.val) : ∃ k < n+1, r ∈ C n k := by
    have H (N : ℕ) (h : r ∈ Ioc (τ n 0).val (τ n N).val) : ∃ k < N, r ∈ C n k := by
      induction N with
      | zero => simp at h
      | succ N ih =>
        by_cases hle : r ≤ (τ n N).val
        · obtain ⟨k, hk, hkr⟩ := ih ⟨h.1, hle⟩
          exact ⟨k, hk.trans (Nat.lt_succ_self _), hkr⟩
        · exact ⟨N, Nat.lt_succ_self _, lt_of_not_ge hle, h.2⟩
    apply H
    simpa only [τ, uniformIntervalSubdivision_zero, uniformIntervalSubdivision_end] using hr
  have hF (n : ℕ) (w : Ω × ℝ) (k : ℕ) (hk : k < n+1) (hw : w.2 ∈ C n k) :
      F n w = G (τ n k) w.1 := by
    classical
    unfold F
    rw [Finset.sum_eq_single k]
    · exact indicator_of_mem hw _
    · intro j hj hjk
      apply indicator_of_notMem
      intro hjw
      rcases lt_or_gt_of_ne hjk with h | h
      · exact not_lt_of_ge (hjw.2.trans (hmono n (Nat.succ_le_of_lt h))) hw.1
      · exact not_lt_of_ge (hw.2.trans (hmono n (Nat.succ_le_of_lt h))) hjw.1
    · exact fun hn => (hn (Finset.mem_range.mpr hk)).elim
  have hhr : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc s.val t.val :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hhb : ∀ᵐ w : Ω × ℝ ∂ν, ∀ u, ‖G u w.1‖ ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae hb
  have hhc : ∀ᵐ w : Ω × ℝ ∂ν, Continuous (G · w.1) :=
    Measure.quasiMeasurePreserving_fst.ae hc
  have hWi : Integrable Q ν := hqi.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioc_subset_Ioc s.property.1 t.property.2) le_rfl))
  have hGCm (u : Icc (0 : ℝ) T) : Measurable (G u) :=
    hGm.comp (measurable_const.prodMk measurable_id)
  have hFm (n : ℕ) : Measurable (F n) := by
    apply Finset.measurable_sum
    intro k hk
    have he : (fun w : Ω × ℝ => (C n k).indicator (fun _ => G (τ n k) w.1) w.2) =
        (Prod.snd ⁻¹' C n k).indicator (fun w => G (τ n k) w.1) := by
      funext w
      rfl
    rw [he]
    exact ((hGCm _).comp measurable_fst).indicator (measurable_snd measurableSet_Ioc)
  have hFbound (n : ℕ) : ∀ᵐ w ∂ν, ‖F n w‖ ≤ R := by
    filter_upwards [hhr, hhb] with w hw hb
    obtain ⟨k, hk, hkr⟩ := hcover n w.2 hw
    rw [hF n w k hk hkr]
    exact hb _
  have hFi (n : ℕ) : Integrable (fun w => F n w * Q w) ν := by
    apply (hWi.norm.const_mul R).mono' ((hFm n).mul hqm).aestronglyMeasurable
    filter_upwards [hFbound n] with w hw
    change ‖F n w * Q w‖ ≤ R * ‖Q w‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hconv : ∀ᵐ w ∂ν, Tendsto (fun n => F n w) atTop (𝓝 (W w)) := by
    filter_upwards [hhr, hhc] with w hw hc
    have hwv : (scalarTimeClamp T hT w.2).val = w.2 :=
      scalarTimeClamp_value T hT w.2 ⟨s.property.1.trans hw.1.le, hw.2.trans t.property.2⟩
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨a, ha, hua⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) e he
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (uniform_mesh_tendsto_zero (t.val - s.val)) a ha
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, hk, hkr⟩ := hcover n w.2 hw
    rw [hF n w k hk hkr]
    apply hua
    change |(τ n k).val - (scalarTimeClamp T hT w.2).val| < a
    rw [hwv, abs_of_nonpos (sub_nonpos.mpr hkr.1.le), neg_sub]
    have hlen : (τ n (k+1)).val - (τ n k).val < a := by
      rw [uniformIntervalSubdivision_cell s t hst n k hk]
      exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn)
    exact (sub_le_sub_right hkr.2 _).trans_lt hlen
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (f := fun w => W w * Q w)
    (fun w => R * ‖Q w‖) (fun n => (hFi n).aestronglyMeasurable) (hWi.norm.const_mul R)
    (fun n => (hFbound n).mono (fun w h => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (hconv.mono (fun w h => h.mul_const (Q w)))
  have hEq_path (n : ℕ) : (fun ω => ∫ r in Ioc s.val t.val, F n (ω,r)*q r ω) =ᵐ[μ]
      fun ω => ∑ k ∈ Finset.range (n+1), G (τ n k) ω *
        (A (τ n (k+1)) ω - A (τ n k) ω) := by
    filter_upwards [hqi.prod_right_ae] with ω hi
    change IntegrableOn (q · ω) (Ioc 0 T) at hi
    have hℓ (u : Icc (0 : ℝ) T) : IntervalIntegrable (q · ω) volume 0 u.val :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le u.property.1).2
        (hi.mono_set (Ioc_subset_Ioc le_rfl u.property.2))
    have hInd (k : ℕ) : (fun r => (C n k).indicator (fun _ => G (τ n k) ω) r * q r ω) =
        (C n k).indicator (fun r => G (τ n k) ω * q r ω) := by
      funext r
      exact (indicator_mul_left (C n k) (fun _ => G (τ n k) ω) (q · ω)).symm
    have hstep (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        Integrable (fun r => (C n k).indicator (fun _ => G (τ n k) ω) r * q r ω)
          (volume.restrict (Ioc s.val t.val)) := by
      rw [hInd k]
      exact ((hi.mono_set (Ioc_subset_Ioc s.property.1 t.property.2)).const_mul _).indicator measurableSet_Ioc
    change (∫ r in Ioc s.val t.val, F n (ω, r) * q r ω) = _
    simp only [F, Finset.sum_mul]
    rw [integral_finsetSum _ hstep]
    apply Finset.sum_congr rfl
    intro k hk
    have hkt := hCsub n k (Finset.mem_range.mp hk)
    change (∫ r in Ioc s.val t.val, (C n k).indicator (fun _ => G (τ n k) ω) r * q r ω) = _
    rw [hInd k, integral_indicator measurableSet_Ioc]
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hkt, integral_const_mul]
    congr 1
    dsimp only [A]
    rw [← intervalIntegral.integral_of_le (hmono n (Nat.le_succ k)),
      ← intervalIntegral.integral_of_le (τ n (k+1)).property.1,
      ← intervalIntegral.integral_of_le (τ n k).property.1]
    exact (intervalIntegral.integral_interval_sub_left (hℓ _) (hℓ _)).symm
  refine ⟨hlim.congr' (Eventually.of_forall (fun n =>
    (integral_prod _ (hFi n)).trans (integral_congr_ae (hEq_path n)))), ?_⟩
  let err := fun (n : ℕ) (w : Ω × ℝ) => ‖F n w*Q w-W w*Q w‖
  have hWm : Measurable W := hGm.comp
    (((scalarTimeClamp _ _).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
  have hWb : ∀ᵐ w ∂ν, ‖W w‖ ≤ R := hhb.mono (fun w h => h _)
  have hWQ : Integrable (fun w => W w*Q w) ν :=
    hWi.bdd_mul hWm.aestronglyMeasurable hWb
  have hErr (n : ℕ) : Integrable (err n) ν := ((hFi n).sub hWQ).norm
  have hErr_b (n : ℕ) : ∀ᵐ w ∂ν, ‖err n w‖ ≤ (R+R)*‖Q w‖ := by
    filter_upwards [hFbound n,hWb] with w h₁ h₂
    rw [Real.norm_of_nonneg (norm_nonneg _),← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)
  have hErr_c : ∀ᵐ w ∂ν, Tendsto (fun n => err n w) atTop (𝓝 0) := by
    filter_upwards [hconv] with w h
    simpa only [err,sub_self,norm_zero] using ((h.mul_const (Q w)).sub_const (W w*Q w)).norm
  have hErr_lim : Tendsto (fun n => ∫ w, err n w ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => (0 : ℝ))
        (fun w => (R+R)*‖Q w‖) (fun n => (hErr n).aestronglyMeasurable)
        (hWi.norm.const_mul (R+R)) hErr_b hErr_c
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) ?_ hErr_lim
  intro n
  rw [integral_prod _ (hErr n)]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (hErr n).integral_prod_left
  filter_upwards [hEq_path n,(hFi n).prod_right_ae,hWQ.prod_right_ae] with ω hEq hIn₁ hIn₂
  rw [← hEq,← integral_sub hIn₁ hIn₂]
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioc s.val t.val))
    (fun r : ℝ => F n (ω,r)*Q (ω,r)-W (ω,r)*Q (ω,r))
  exact h

/-- Predictable weighted clock sums converge in expectation. -/
theorem tendsto_expected_clock_density_sums
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (R : ℝ)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ R) :
    let τ := uniformIntervalSubdivision s t hst
    let A := fun (t : Icc (0 : ℝ) T) ω => ∫ r in Ioc 0 t.val, q r ω
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω *
      (A (τ n (k+1)) ω - A (τ n k) ω) ∂μ) atTop
      (𝓝 (∫ w : Ω × ℝ, G (scalarTimeClamp T hT w.2) w.1 * q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val)))) :=
  (tendsto_clock_density_sums_aux hT μ s t hst G q hGm hqm hqi hc R hb).1

/-- Predictable weighted clock sums converge in L¹ to the actual
pathwise weighted integral on the time interval. -/
theorem tendsto_clock_density_sums_L1
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (R : ℝ)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ R) :
    let τ := uniformIntervalSubdivision s t hst
    let A := fun (t : Icc (0 : ℝ) T) ω => ∫ r in Ioc 0 t.val, q r ω
    Tendsto (fun n => ∫ ω, |(∑ k ∈ Finset.range (n+1), G (τ n k) ω *
      (A (τ n (k+1)) ω - A (τ n k) ω)) -
      (∫ r in Ioc s.val t.val, G (scalarTimeClamp T hT r) ω*q r ω)| ∂μ) atTop (𝓝 0) :=
  (tendsto_clock_density_sums_aux hT μ s t hst G q hGm hqm hqi hc R hb).2

end LSV
