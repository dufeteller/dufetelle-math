/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeCellCentering
import Foundations.Analysis.UniformIntervalSubdivision

/-! Affine interpolation of Bochner primitives and global time mesh estimates. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Local squared-error bounds over adjacent cells add without an extra
factor depending on the number of time steps. -/
theorem integral_norm_sq_le_of_timeMesh {a : ℕ → ℝ} {n : ℕ} (ha : Monotone a)
    (e : ℝ → E) (g : ℝ → F) {k : ℝ}
    (he : IntegrableOn (fun t => ‖e t‖^2) (Ioc (a 0) (a n)))
    (hg : IntegrableOn (fun t => ‖g t‖^2) (Ioc (a 0) (a n)))
    (hm : ∀ j < n, a (j+1) - a j ≤ k)
    (hc : ∀ j < n, (∫ t in Ioc (a j) (a (j+1)), ‖e t‖^2) ≤
      (a (j+1) - a j)^2 * ∫ t in Ioc (a j) (a (j+1)), ‖g t‖^2) :
    (∫ t in Ioc (a 0) (a n), ‖e t‖^2) ≤ k^2 * ∫ t in Ioc (a 0) (a n), ‖g t‖^2 := by
  have hadj (j : ℕ) : a j ≤ a (j+1) := ha (Nat.le_succ _)
  have hSub (j : ℕ) (hj : j < n) : Ioc (a j) (a (j+1)) ⊆ Ioc (a 0) (a n) :=
    Ioc_subset_Ioc (ha (Nat.zero_le j)) (ha hj)
  have hsum (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc (a 0) (a n))) :
      (∫ t in Ioc (a 0) (a n), f t) = ∑ j ∈ Finset.range n, ∫ t in Ioc (a j) (a (j+1)), f t := by
    have h := sum_integral_adjacent_intervals (a := a) (f := f) (μ := volume)
      fun j hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hadj j)).mpr
        (hf.mono_set (hSub j hj))
    simpa only [integral_of_le (hadj _), integral_of_le (ha (Nat.zero_le n))] using h.symm
  rw [hsum _ he, hsum _ hg, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (hc j (Finset.mem_range.mp hj)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr (hadj j)) (hm j (Finset.mem_range.mp hj)) 2)
    (integral_nonneg fun _ => sq_nonneg _)

section Interpolation

variable [NormedSpace ℝ E]

/-- Average rate on one cell. A cell of length zero contributes zero. -/
noncomputable def timeMeshCellAverage (a : ℕ → ℝ) (v : ℝ → E) (j : ℕ) : E :=
  (a (j+1) - a j)⁻¹ • ∫ t in a j..a (j+1), v t

/-- Piecewise constant rate associated with a finite time mesh. -/
noncomputable def timeMeshAverageRate (a : ℕ → ℝ) (n : ℕ) (v : ℝ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range n, (Ioc (a j) (a (j+1))).indicator (fun _ => timeMeshCellAverage a v j) t

/-- The piecewise rate equals the cell average throughout that cell. -/
theorem timeMeshAverageRate_apply_of_mem {a : ℕ → ℝ} (ha : Monotone a) {n j : ℕ}
    (hj : j < n) (v : ℝ → E) {t : ℝ} (ht : t ∈ Ioc (a j) (a (j+1))) :
    timeMeshAverageRate a n v t = timeMeshCellAverage a v j := by
  classical
  unfold timeMeshAverageRate
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (fun i _ hij => ?_), indicator_of_mem ht]
  refine indicator_of_notMem ?_ _
  intro hi
  rcases hij.lt_or_gt with hij | hij
  · exact (not_lt_of_ge (hi.2.trans (ha hij))) ht.1
  · exact (not_lt_of_ge (ht.2.trans (ha hij))) hi.1

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem timeMeshAverageRate_intervalIntegrable_of_le {a : ℕ → ℝ} (ha : Monotone a)
    {n j : ℕ} (hj : j < n) (v : ℝ → E) {r : ℝ} (hlo : a j ≤ r) (hhi : r ≤ a (j+1)) :
    IntervalIntegrable (timeMeshAverageRate a n v) volume (a j) r := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mpr
  refine (integrableOn_const (C := timeMeshCellAverage a v j) (by simp [Real.volume_Ioc])).congr_fun
    (fun t ht => (timeMeshAverageRate_apply_of_mem ha hj v ⟨ht.1, ht.2.trans hhi⟩).symm) measurableSet_Ioc

/-- Each cell average preserves the exact integral of the original rate. -/
theorem intervalIntegral_timeMeshAverageRate_cell {a : ℕ → ℝ} (ha : Monotone a) {n j : ℕ}
    (hj : j < n) (v : ℝ → E) :
    (∫ t in a j..a (j+1), timeMeshAverageRate a n v t) = ∫ t in a j..a (j+1), v t := by
  have hle : a j ≤ a (j+1) := ha (Nat.le_succ _)
  rcases hle.eq_or_lt with h | h
  · simp [h]
  have he : (∫ t in a j..a (j+1), timeMeshAverageRate a n v t) =
      ∫ _ in a j..a (j+1), timeMeshCellAverage a v j := by
    rw [integral_of_le hle, integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => timeMeshAverageRate_apply_of_mem ha hj v ht
  rw [he, intervalIntegral.integral_const, timeMeshCellAverage, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'), one_smul]

/-- Integrating the mesh rate up to any node recovers the original integral. -/
theorem intervalIntegral_timeMeshAverageRate_node {a : ℕ → ℝ} (ha : Monotone a) {n j : ℕ}
    (hj : j ≤ n) (v : ℝ → E) (hv : IntervalIntegrable v volume (a 0) (a n)) :
    (∫ t in a 0..a j, timeMeshAverageRate a n v t) = ∫ t in a 0..a j, v t := by
  have hp := sum_integral_adjacent_intervals (a := a) (n := j) (f := timeMeshAverageRate a n v)
    fun i hi => timeMeshAverageRate_intervalIntegrable_of_le ha (hi.trans_le hj) v (ha (Nat.le_succ _)) le_rfl
  have hf := sum_integral_adjacent_intervals (a := a) (n := j) (f := v) fun i hi =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.le_succ i))).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.zero_le n))).mp hv).mono_set
        (Ioc_subset_Ioc (ha (Nat.zero_le i)) (ha (hi.trans_le hj))))
  rw [← hp, ← hf]
  exact Finset.sum_congr rfl fun i hi =>
    intervalIntegral_timeMeshAverageRate_cell ha ((Finset.mem_range.mp hi).trans_le hj) v

/-- The primitive of the mesh rate is the affine interpolant of the
original primitive on each cell. -/
theorem intervalIntegral_timeMeshAverageRate_affine {a : ℕ → ℝ} (ha : Monotone a) {n j : ℕ}
    (hj : j < n) (v : ℝ → E) (hv : IntervalIntegrable v volume (a 0) (a n))
    {t : ℝ} (ht : t ∈ Icc (a j) (a (j+1))) :
    (∫ s in a 0..t, timeMeshAverageRate a n v s) =
      (∫ s in a 0..a j, v s) + (t-a j) • timeMeshCellAverage a v j := by
  let r := timeMeshAverageRate a n v
  have h₁ : IntervalIntegrable r volume (a 0) (a j) :=
    IntervalIntegrable.trans_iterate (a := a) fun i hi =>
      timeMeshAverageRate_intervalIntegrable_of_le ha (hi.trans hj) v (ha (Nat.le_succ _)) le_rfl
  have h₂ : IntervalIntegrable r volume (a j) t :=
    timeMeshAverageRate_intervalIntegrable_of_le ha hj v ht.1 ht.2
  have he : (∫ s in a j..t, r s) = (t-a j) • timeMeshCellAverage a v j := by
    rw [integral_of_le ht.1, ← intervalIntegral.integral_const, integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      timeMeshAverageRate_apply_of_mem ha hj v ⟨hs.1, hs.2.trans ht.2⟩
  change (∫ s in a 0..t, r s) = _
  rw [← integral_add_adjacent_intervals h₁ h₂, he]
  rw [show (∫ s in a 0..a j, r s) = ∫ s in a 0..a j, v s from
    intervalIntegral_timeMeshAverageRate_node ha hj.le v hv]

omit [CompleteSpace E] in
/-- The interpolated primitive is continuous on the mesh interval, including at
the nodes where the averaged rate can jump. -/
theorem continuousOn_timeMeshAveragePrimitive {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) (v : ℝ → E) :
    ContinuousOn (fun t => ∫ s in a 0..t, timeMeshAverageRate a n v s) (Icc (a 0) (a n)) := by
  have hp : IntervalIntegrable (timeMeshAverageRate a n v) volume (a 0) (a n) :=
    IntervalIntegrable.trans_iterate (a := a) fun i hi =>
      timeMeshAverageRate_intervalIntegrable_of_le ha hi v (ha (Nat.le_succ _)) le_rfl
  rw [← uIcc_of_le (ha (Nat.zero_le n))]
  exact continuousOn_primitive_interval' hp left_mem_uIcc

end Interpolation

section MeshError

variable [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem lp_two_norm_sq_eq_integral {μ : Measure ℝ} (u : Lp E 2 μ) :
    ‖u‖^2 = ∫ t, ‖u t‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The affine interpolant of a primitive has global `L²` error at most
the largest mesh width times the `L²` norm of the original rate. -/
theorem integral_timeMeshAveragePrimitive_error_sq_le {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ)
    (f : ℝ → E) (hf : MemLp f 2 (volume.restrict (Ioc (a 0) (a n)))) {k : ℝ}
    (hk : ∀ j < n, a (j+1) - a j ≤ k) :
    (∫ t in Ioc (a 0) (a n), ‖(∫ s in a 0..t, f s) -
      ∫ s in a 0..t, timeMeshAverageRate a n f s‖^2) ≤
      k^2 * ∫ t in Ioc (a 0) (a n), ‖f t‖^2 := by
  let e (t : ℝ) := (∫ s in a 0..t, f s) - ∫ s in a 0..t, timeMeshAverageRate a n f s
  have h0n := ha (Nat.zero_le n)
  have hfi : IntervalIntegrable f volume (a 0) (a n) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mpr (hf.integrable (by norm_num))
  have hec : ContinuousOn e (Icc (a 0) (a n)) := by
    apply ContinuousOn.sub
    · rw [← uIcc_of_le h0n]
      exact continuousOn_primitive_interval' hfi left_mem_uIcc
    · exact continuousOn_timeMeshAveragePrimitive ha n f
  have hei : IntegrableOn (fun t => ‖e t‖^2) (Ioc (a 0) (a n)) :=
    (hec.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfn : IntegrableOn (fun t => ‖f t‖^2) (Ioc (a 0) (a n)) :=
    hf.integrable_norm_pow (p := 2) (by decide)
  apply integral_norm_sq_le_of_timeMesh ha e f hei hfn hk
  intro j hj
  have hjle := ha (Nat.le_succ j)
  rcases hjle.eq_or_lt with h | h
  · simp [h]
  let ν := volume.restrict (Ioc (a j) (a (j+1)))
  have hsub : Ioc (a j) (a (j+1)) ⊆ Ioc (a 0) (a n) :=
    Ioc_subset_Ioc (ha (Nat.zero_le j)) (ha hj)
  have hlocal : MemLp f 2 ν := hf.mono_measure (Measure.restrict_mono_set volume hsub)
  let F := hlocal.toLp f
  let m := (ν.real univ)⁻¹ • ∫ s, F s ∂ν
  have hν : ν.real univ = a (j+1) - a j := by
    simp [ν, Measure.real, Real.volume_Ioc, h.le]
  have hm : m = timeMeshCellAverage a f j := by
    rw [timeMeshCellAverage, intervalIntegral.integral_of_le h.le]
    dsimp only [m]
    rw [hν, integral_congr_ae (MemLp.coeFn_toLp hlocal)]
  let R := timePrimitiveLp (a j) F - timePrimitiveLp (a j) (Lp.const 2 ν m)
  have hR : R =ᵐ[ν] e := by
    filter_upwards [Lp.coeFn_sub (timePrimitiveLp (a j) F) (timePrimitiveLp (a j) (Lp.const 2 ν m)),
      timePrimitiveLp_coe (a j) F, timePrimitiveLp_const_on_interval (a := a j) (b := a (j+1)) m,
      ae_restrict_mem (μ := volume) (s := Ioc (a j) (a (j+1))) measurableSet_Ioc] with t hs hp hm' ht
    have hsubt : Ioc (a j) t ⊆ Ioc (a j) (a (j+1)) := Ioc_subset_Ioc_right ht.2
    have hμ : ν.restrict (Ioc (a j) t) = volume.restrict (Ioc (a j) t) :=
      Measure.restrict_restrict_of_subset hsubt
    have hi : (∫ s in a j..t, F s ∂ν) = ∫ s in a j..t, f s := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le, ← hμ]
      exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp hlocal))
    have hjI : IntervalIntegrable f volume (a 0) (a j) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.zero_le j))).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mp hfi).mono_set
          (Ioc_subset_Ioc le_rfl (ha hj.le)))
    have htI : IntervalIntegrable f volume (a j) t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mp hfi).mono_set (hsubt.trans hsub))
    change R t = e t at ⊢
    change R t = _ at hs
    change (timePrimitiveLp (a j) (Lp.const 2 ν m)) t = (t - a j) • m at hm'
    rw [hs]
    simp only [Pi.sub_apply]
    dsimp only [e]
    rw [hp, hm', hm, hi,
      intervalIntegral_timeMeshAverageRate_affine ha hj f hfi (Ioc_subset_Icc_self ht),
      ← integral_add_adjacent_intervals hjI htI]
    abel
  have hRn : ‖R‖ ≤ (a (j+1) - a j) * ‖F‖ := by
    have hνpos : 0 < ν.real univ := by rw [hν]; exact sub_pos.mpr h
    rw [← hν]
    exact norm_timePrimitiveLp_sub_primitive_cell_average_le hνpos (a j) F
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hRn 2
  rw [mul_pow, lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral] at hsq
  have heq : (∫ t, ‖R t‖^2 ∂ν) = ∫ t, ‖e t‖^2 ∂ν :=
    MeasureTheory.integral_congr_ae (hR.mono fun t ht => congrArg (fun w : E => ‖w‖^2) ht)
  have hfeq : (∫ t, ‖F t‖^2 ∂ν) = ∫ t, ‖f t‖^2 ∂ν :=
    MeasureTheory.integral_congr_ae ((MemLp.coeFn_toLp hlocal).mono fun t ht =>
      congrArg (fun w : E => ‖w‖^2) ht)
  rw [heq, hfeq] at hsq
  exact hsq

/-- Cell averaging approximates a primitive rate with `L²` error bounded
by the largest mesh width times the `L²` norm of the rate derivative. -/
theorem integral_timeMeshAverageRate_error_sq_le {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ)
    (v₀ : E) (g : ℝ → E) (hg : MemLp g 2 (volume.restrict (Ioc (a 0) (a n)))) {k : ℝ}
    (hk : ∀ j < n, a (j+1) - a j ≤ k) :
    let v (t : ℝ) := v₀ + ∫ s in a 0..t, g s
    (∫ t in Ioc (a 0) (a n), ‖v t - timeMeshAverageRate a n v t‖^2) ≤
      k^2 * ∫ t in Ioc (a 0) (a n), ‖g t‖^2 := by
  intro v
  let e (t : ℝ) := v t - timeMeshAverageRate a n v t
  let μ := volume.restrict (Ioc (a 0) (a n))
  have h0n := ha (Nat.zero_le n)
  have hgi : IntervalIntegrable g volume (a 0) (a n) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mpr (hg.integrable (by norm_num))
  have hvc : ContinuousOn v (Icc (a 0) (a n)) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le h0n]
    exact continuousOn_primitive_interval' hgi left_mem_uIcc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  have hv : MemLp v 2 μ := by
    apply MemLp.of_bound ((hvc.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono_set volume Ioc_subset_Icc_self)) B
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (a 0) (a n)) measurableSet_Ioc]
      with t ht using hB t (Ioc_subset_Icc_self ht)
  have hr : MemLp (timeMeshAverageRate a n v) 2 μ :=
    memLp_finsetSum _ fun j _ => (memLp_const _).indicator measurableSet_Ioc
  have he : IntegrableOn (fun t => ‖e t‖^2) (Ioc (a 0) (a n)) :=
    (hv.sub hr).integrable_norm_pow (p := 2) (by decide)
  have hgn : IntegrableOn (fun t => ‖g t‖^2) (Ioc (a 0) (a n)) :=
    hg.integrable_norm_pow (p := 2) (by decide)
  apply integral_norm_sq_le_of_timeMesh ha e g he hgn hk
  intro j hj
  have hjle := ha (Nat.le_succ j)
  rcases hjle.eq_or_lt with h | h
  · simp [h]
  let ν := volume.restrict (Ioc (a j) (a (j+1)))
  have hsub : Ioc (a j) (a (j+1)) ⊆ Ioc (a 0) (a n) :=
    Ioc_subset_Ioc (ha (Nat.zero_le j)) (ha hj)
  have hlocal : MemLp g 2 ν := hg.mono_measure (Measure.restrict_mono_set volume hsub)
  let G := hlocal.toLp g
  let P := timePrimitiveLp (a j) G
  let m := (ν.real univ)⁻¹ • ∫ t, P t ∂ν
  have hν : ν.real univ = a (j+1) - a j := by
    simp [ν, Measure.real, Real.volume_Ioc, h.le]
  have hνpos : 0 < ν.real univ := by rw [hν]; exact sub_pos.mpr h
  have hV : v =ᵐ[ν] fun t => v (a j) + P t := by
    filter_upwards [timePrimitiveLp_coe (a j) G,
      ae_restrict_mem (μ := volume) (s := Ioc (a j) (a (j+1))) measurableSet_Ioc] with t hp ht
    have hsubt : Ioc (a j) t ⊆ Ioc (a j) (a (j+1)) := Ioc_subset_Ioc_right ht.2
    have hμ : ν.restrict (Ioc (a j) t) = volume.restrict (Ioc (a j) t) :=
      Measure.restrict_restrict_of_subset hsubt
    have hi : (∫ s in a j..t, G s ∂ν) = ∫ s in a j..t, g s := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le, ← hμ]
      exact MeasureTheory.integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp hlocal))
    have hjI : IntervalIntegrable g volume (a 0) (a j) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.zero_le j))).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mp hgi).mono_set
          (Ioc_subset_Ioc le_rfl (ha hj.le)))
    have htI : IntervalIntegrable g volume (a j) t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le h0n).mp hgi).mono_set (hsubt.trans hsub))
    change P t = _ at hp
    rw [hp, hi]
    dsimp only [v]
    rw [← integral_add_adjacent_intervals hjI htI, add_assoc]
  have hm : timeMeshCellAverage a v j = v (a j) + m := by
    rw [timeMeshCellAverage, intervalIntegral.integral_of_le h.le, ← hν]
    change _ • (∫ t, v t ∂ν) = _
    rw [MeasureTheory.integral_congr_ae hV, integral_add (integrable_const _)
      ((Lp.memLp P).integrable (by norm_num)), MeasureTheory.integral_const, smul_add, smul_smul,
      inv_mul_cancel₀ hνpos.ne', one_smul]
  let R := P - Lp.const 2 ν m
  have hR : R =ᵐ[ν] e := by
    filter_upwards [Lp.coeFn_sub P (Lp.const 2 ν m), Lp.coeFn_const 2 ν m, hV,
      ae_restrict_mem (μ := volume) (s := Ioc (a j) (a (j+1))) measurableSet_Ioc] with t hs hc hv' ht
    change R t = _ at hs
    rw [hs]
    simp only [Pi.sub_apply, hc, e, hv', timeMeshAverageRate_apply_of_mem ha hj v ht, hm]
    abel
  have hRn : ‖R‖ ≤ (a (j+1) - a j) * ‖G‖ := by
    rw [← hν]
    exact norm_centered_timePrimitiveLp_le hνpos (a j) G
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hRn 2
  rw [mul_pow, lp_two_norm_sq_eq_integral, lp_two_norm_sq_eq_integral] at hsq
  have heq : (∫ t, ‖R t‖^2 ∂ν) = ∫ t, ‖e t‖^2 ∂ν :=
    MeasureTheory.integral_congr_ae (hR.mono fun t ht => congrArg (fun w : E => ‖w‖^2) ht)
  have hgeq : (∫ t, ‖G t‖^2 ∂ν) = ∫ t, ‖g t‖^2 ∂ν :=
    MeasureTheory.integral_congr_ae ((MemLp.coeFn_toLp hlocal).mono fun t ht =>
      congrArg (fun w : E => ‖w‖^2) ht)
  rw [heq, hgeq] at hsq
  exact hsq

/-- Nodes of the uniform mesh of `[0,T]`, held at `T` after the last cell. -/
noncomputable def uniformTimeMesh {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (j : ℕ) : ℝ :=
  (LSV.uniformIntervalSubdivision ⟨0, left_mem_Icc.mpr hT⟩ ⟨T, right_mem_Icc.mpr hT⟩ hT n j).val

/-- The two time approximation estimates on the uniform mesh of width `T/(n+1)`. -/
theorem integral_uniformTimeMesh_error_sq_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (v₀ : E) (f : ℝ → E)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let a := uniformTimeMesh hT n
    let v (t : ℝ) := v₀ + ∫ s in 0..t, f s
    (∫ t in Ioc 0 T, ‖(∫ s in 0..t, f s) -
      ∫ s in 0..t, timeMeshAverageRate a (n+1) f s‖^2) ≤
      (T/((n : ℝ)+1))^2 * (∫ t in Ioc 0 T, ‖f t‖^2) ∧
    (∫ t in Ioc 0 T, ‖v t - timeMeshAverageRate a (n+1) v t‖^2) ≤
      (T/((n : ℝ)+1))^2 * (∫ t in Ioc 0 T, ‖f t‖^2) := by
  intro a v
  let s : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  let t : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT⟩
  have hst : s ≤ t := hT
  have h0 : a 0 = 0 := congrArg Subtype.val (LSV.uniformIntervalSubdivision_zero s t hst n)
  have h1 : a (n+1) = T := congrArg Subtype.val (LSV.uniformIntervalSubdivision_end s t hst n)
  have ha : Monotone a := LSV.uniformIntervalSubdivision_monotone s t hst n
  have hw (j : ℕ) (hj : j < n+1) : a (j+1) - a j ≤ T/((n : ℝ)+1) := by
    apply le_of_eq
    change (LSV.uniformIntervalSubdivision s t hst n (j+1)).val -
      (LSV.uniformIntervalSubdivision s t hst n j).val = T/((n : ℝ)+1)
    simpa only [s, t, sub_zero] using LSV.uniformIntervalSubdivision_cell s t hst n j hj
  have hh : MemLp f 2 (volume.restrict (Ioc (a 0) (a (n+1)))) := by simpa only [h0, h1] using hf
  constructor
  · simpa only [h0, h1] using integral_timeMeshAveragePrimitive_error_sq_le ha (n+1) f hh hw
  · simpa only [h0, h1] using integral_timeMeshAverageRate_error_sq_le ha (n+1) v₀ f hh hw

end MeshError

end DufetelleMath.Analysis
