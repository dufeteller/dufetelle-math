/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeMeshInterpolation
import Mathlib.Order.Interval.Set.Union

/-! Bochner step rates, affine primitives, and their time mesh errors. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace

namespace DufetelleMath.Analysis

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def cellConstantLpLinear {μ : Measure ℝ} [IsFiniteMeasure μ] (l r : ℝ) : E →ₗ[ℝ] Lp E 2 μ where
  toFun c := indicatorConstLp 2 (s := Ioc l r) measurableSet_Ioc (measure_ne_top μ _) c
  map_add' c d := indicatorConstLp_add.symm
  map_smul' a c := by
    apply Lp.ext
    let Q := fun d : E => indicatorConstLp 2 (s := Ioc l r) measurableSet_Ioc (measure_ne_top μ _) d
    filter_upwards [indicatorConstLp_coeFn (p := 2) (s := Ioc l r) (c := a • c),
      indicatorConstLp_coeFn (p := 2) (s := Ioc l r) (c := c), Lp.coeFn_smul a (Q c)]
        with t ht hc hs
    change Q (a • c) t = (a • Q c) t
    rw [hs, ht]
    simp only [Pi.smul_apply]
    rw [hc]
    by_cases hm : t ∈ Ioc l r <;> simp [hm]

/-- Piecewise constant rates obtained from one value per cell. -/
def timeMeshStepRate {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℕ → ℝ) (n : ℕ) :
    (Fin n → E) →ₗ[ℝ] Lp E 2 μ :=
  ∑ j : Fin n, (cellConstantLpLinear (a j) (a (j.val+1))).comp (LinearMap.proj j)

/-- The Bochner rate agrees with the coefficient of the containing cell. -/
theorem timeMeshStepRate_ae_of_mem {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a : ℕ → ℝ} (ha : Monotone a) {n : ℕ} (c : Fin n → E) :
    ∀ᵐ t ∂μ, ∀ j : Fin n, t ∈ Ioc (a j) (a (j.val+1)) → timeMeshStepRate (μ := μ) a n c t = c j := by
  let F (j : Fin n) : Lp E 2 μ := cellConstantLpLinear (a j) (a (j.val+1)) (c j)
  have he : ∀ᵐ t ∂μ, ∀ j : Fin n, F j t = (Ioc (a j) (a (j.val+1))).indicator (fun _ => c j) t :=
    ae_all_iff.mpr fun j => indicatorConstLp_coeFn (μ := μ)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top μ _)
  have hsum : timeMeshStepRate (μ := μ) a n c = ∑ j : Fin n, F j := by
    simp only [timeMeshStepRate, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, F]
  rw [hsum]
  filter_upwards [he, Lp.coeFn_finsetSum Finset.univ F] with t ht hs j hj
  rw [hs]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim), ht,
    Set.indicator_of_mem hj]
  rw [ht, Set.indicator_of_notMem]
  intro hi
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases hij'.lt_or_gt with h | h
  · exact (not_lt_of_ge (hi.2.trans (ha h))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (ha h))) hi.1

/-- On the union of the cells, the step rate determined by the cell
averages agrees with the time mesh approximation. -/
theorem timeMeshStepRate_averages_ae {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) (v : ℝ → E) :
    let ν := (volume : Measure ℝ).restrict (Ioc (a 0) (a n))
    timeMeshStepRate (μ := ν) a n (fun j => timeMeshCellAverage a v j) =ᵐ[ν] timeMeshAverageRate a n v := by
  intro ν
  filter_upwards [timeMeshStepRate_ae_of_mem (μ := ν) ha (fun j : Fin n => timeMeshCellAverage a v j),
    ae_restrict_mem (μ := volume) (s := Ioc (a 0) (a n)) measurableSet_Ioc] with t hf ht
  obtain ⟨j, hj, htj⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n a ht)
  exact (hf ⟨j, Finset.mem_range.mp hj⟩ htj).trans
    (timeMeshAverageRate_apply_of_mem ha (Finset.mem_range.mp hj) v htj).symm

variable [CompleteSpace E] [CompleteSpace F]

/-- The primitive of the step rate is continuous, zero initially and affine
with the given rate throughout each closed time cell. -/
theorem timeMeshStepPrimitive_spec {a : ℕ → ℝ} (ha : Monotone a) {n : ℕ} (c : Fin n → E) :
    let ν := (volume : Measure ℝ).restrict (Ioc (a 0) (a n))
    let q := timeMeshStepRate (μ := ν) a n c
    let u (t : ℝ) := ∫ s in a 0..t, q s ∂ν
    Continuous u ∧ u (a 0) = 0 ∧ timePrimitiveLp (a 0) q =ᵐ[ν] u ∧
      ∀ (j : Fin n) (t : ℝ), t ∈ Icc (a j) (a (j.val+1)) → u t = u (a j) + (t-a j) • c j := by
  intro ν q u
  have qi : Integrable q ν := (Lp.memLp q).integrable (by norm_num)
  refine ⟨qi.continuous_primitive _, by simp [u], timePrimitiveLp_coe _ _, ?_⟩
  intro j t ht
  have hcell : Ioc (a j) t ⊆ Ioc (a 0) (a n) :=
    Ioc_subset_Ioc (ha (Nat.zero_le _)) (ht.2.trans (ha j.isLt))
  have hc : ∀ᵐ s ∂ν.restrict (Ioc (a j) t), q s = c j := by
    filter_upwards [ae_restrict_of_ae (timeMeshStepRate_ae_of_mem (μ := ν) ha c),
      ae_restrict_mem (μ := ν) (s := Ioc (a j) t) measurableSet_Ioc] with s hs hst
    exact hs j ⟨hst.1, hst.2.trans ht.2⟩
  have he : (∫ s in a j..t, q s ∂ν) = (t-a j) • c j := by
    rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_congr_ae hc,
      show ν.restrict (Ioc (a j) t) = volume.restrict (Ioc (a j) t) from
        Measure.restrict_restrict_of_subset hcell, ← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_const _
  change (∫ s in a 0..t, q s ∂ν) = (∫ s in a 0..a j, q s ∂ν) + (t-a j) • c j
  rw [← integral_add_adjacent_intervals (qi.intervalIntegrable : IntervalIntegrable q ν (a 0) (a j))
    (qi.intervalIntegrable : IntervalIntegrable q ν (a j) t), he]

/-- The same affine identity holds when the cell measure is given by an equality. -/
theorem timeMeshStepPrimitive_spec_of_measure {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    {a : ℕ → ℝ} (ha : Monotone a) {n : ℕ} (c : Fin n → E)
    (hν : ν = volume.restrict (Ioc (a 0) (a n))) :
    let q := timeMeshStepRate (μ := ν) a n c
    let u (t : ℝ) := ∫ s in a 0..t, q s ∂ν
    Continuous u ∧ u (a 0) = 0 ∧ timePrimitiveLp (a 0) q =ᵐ[ν] u ∧
      ∀ (j : Fin n) (t : ℝ), t ∈ Icc (a j) (a (j.val+1)) → u t = u (a j) + (t-a j) • c j := by
  subst ν
  exact timeMeshStepPrimitive_spec ha c

/-- Integrating a high-regularity rate gives a state in the zero-trace graph. -/
def zeroTraceGraphOfRate {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (J : E →L[ℝ] F) (a : ℝ) : Lp E 2 μ →L[ℝ] zeroTraceTimeGraph (μ := μ) J a :=
  ((timePrimitiveLp a).prod (J.compLpL 2 μ)).codRestrict _ (fun u => by
    apply (mem_zeroTraceTimeGraph J a _ _).mpr
    filter_upwards [timePrimitiveLp_coe a u] with t ht
    change J ((timePrimitiveLp a u) t) = ∫ s in a..t, (J.compLpL 2 μ u) s ∂μ at ⊢
    rw [ht]
    calc
      _ = ∫ s in a..t, J (u s) ∂μ :=
        (J.intervalIntegral_comp_comm ((Lp.memLp u).integrable (by norm_num)).intervalIntegrable).symm
      _ = _ := intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae (J.coeFn_compLpL u).symm))

/-- Applying a bounded linear map commutes with the cell average. -/
theorem timeMeshCellAverage_map (J : E →L[ℝ] F) (a : ℕ → ℝ) (v : ℝ → E) (i : ℕ)
    (hi : IntervalIntegrable v volume (a i) (a (i+1))) :
    timeMeshCellAverage a (fun t => J (v t)) i = J (timeMeshCellAverage a v i) := by
  rw [timeMeshCellAverage, timeMeshCellAverage, map_smul, J.intervalIntegral_comp_comm hi]

/-- A bounded linear map commutes with the finite family of cell averages. -/
theorem timeMeshAverageRate_map (J : E →L[ℝ] F) {a : ℕ → ℝ} (ha : Monotone a)
    (n : ℕ) (v : ℝ → E) (hv : IntervalIntegrable v volume (a 0) (a n)) (t : ℝ) :
    timeMeshAverageRate a n (fun r => J (v r)) t = J (timeMeshAverageRate a n v t) := by
  unfold timeMeshAverageRate
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hle : a i ≤ a (i+1) := ha (Nat.le_succ _)
  have hvi : IntervalIntegrable v volume (a i) (a (i+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.zero_le n))).mp hv).mono_set
        (Ioc_subset_Ioc (ha (Nat.zero_le i)) (ha hi')))
  rw [timeMeshCellAverage_map J a v i hvi]
  by_cases h : t ∈ Ioc (a i) (a (i+1)) <;> simp [h]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
private theorem norm_L2_sq_eq_integral {ν : Measure ℝ} (u : Lp G 2 ν) :
    ‖u‖^2 = ∫ t, ‖u t‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

omit [CompleteSpace G] in
private theorem cellPrimitive_restrict_eq {ν : Measure ℝ} {T : ℝ}
    (hν : ν = volume.restrict (Ioc 0 T)) (q : ℝ → G) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∫ r in (0 : ℝ)..t, q r ∂ν) = ∫ r in (0 : ℝ)..t, q r := by
  rw [hν, intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]

/-- The difference of Bochner primitives inherits the global time mesh value estimate. -/
theorem norm_timePrimitiveLp_sub_timeMeshAverageRate_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (q r : Lp G 2 (volume.restrict (Ioc 0 T)))
    (hr : r =ᵐ[volume.restrict (Ioc 0 T)]
      timeMeshAverageRate (uniformTimeMesh hT n) (n+1) q) :
    ‖timePrimitiveLp 0 q - timePrimitiveLp 0 r‖ ≤ T/((n : ℝ)+1) * ‖q‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let M := timeMeshAverageRate (uniformTimeMesh hT n) (n+1) q
  let p := timePrimitiveLp 0 q
  let z := timePrimitiveLp 0 r
  have hS : (p-z : Lp G 2 ν) =ᵐ[ν] fun t => (∫ s in (0 : ℝ)..t, q s) - ∫ s in (0 : ℝ)..t, M s := by
    filter_upwards [Lp.coeFn_sub p z, timePrimitiveLp_coe 0 q, timePrimitiveLp_coe 0 r,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t hp hq hz ht
    have h := intervalIntegral.integral_congr_ae_restrict (a := 0) (b := t) (ae_restrict_of_ae hr)
    change (∫ s in (0 : ℝ)..t, r s ∂ν) = (∫ s in (0 : ℝ)..t, M s ∂ν) at h
    change (p-z) t = p t - z t at hp
    change p t = _ at hq
    change z t = _ at hz
    rw [hp, hq, hz, h, cellPrimitive_restrict_eq (ν := ν) rfl q ht,
      cellPrimitive_restrict_eq (ν := ν) rfl M ht]
  have hb := (integral_uniformTimeMesh_error_sq_le hT n (0 : G) q (Lp.memLp q)).1
  have hnorm : ‖p-z‖^2 = ∫ t, ‖(∫ s in (0 : ℝ)..t, q s) - ∫ s in (0 : ℝ)..t, M s‖^2 ∂ν := by
    rw [norm_L2_sq_eq_integral]
    exact MeasureTheory.integral_congr_ae (hS.mono fun t ht => congrArg (fun x : G => ‖x‖^2) ht)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hnorm, mul_pow, norm_L2_sq_eq_integral]
  exact hb

/-- A primitive rate and its cell averages satisfy the global derivative estimate in the Bochner norm. -/
theorem norm_timeMeshAverageRate_error_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v₀ : G) (g q r : Lp G 2 (volume.restrict (Ioc 0 T)))
    (hq : q =ᵐ[volume.restrict (Ioc 0 T)] fun t => v₀ + ∫ s in (0 : ℝ)..t, g s ∂volume.restrict (Ioc 0 T))
    (hr : r =ᵐ[volume.restrict (Ioc 0 T)]
      timeMeshAverageRate (uniformTimeMesh hT n) (n+1) (fun t => v₀ + ∫ s in (0 : ℝ)..t, g s)) :
    ‖q-r‖ ≤ T/((n : ℝ)+1) * ‖g‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let v (t : ℝ) := v₀ + ∫ s in (0 : ℝ)..t, g s
  let M := timeMeshAverageRate (uniformTimeMesh hT n) (n+1) v
  have hS : (q-r : Lp G 2 ν) =ᵐ[ν] fun t => v t - M t := by
    filter_upwards [Lp.coeFn_sub q r, hq, hr,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t hs ht hrt hmem
    change (q-r) t = q t - r t at hs
    change r t = M t at hrt
    rw [hs, ht, hrt, cellPrimitive_restrict_eq (ν := ν) rfl g hmem]
  have hb := (integral_uniformTimeMesh_error_sq_le hT n v₀ g (Lp.memLp g)).2
  have hnorm : ‖q-r‖^2 = ∫ t, ‖v t - M t‖^2 ∂ν := by
    rw [norm_L2_sq_eq_integral]
    exact MeasureTheory.integral_congr_ae (hS.mono fun t ht => congrArg (fun x : G => ‖x‖^2) ht)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hnorm, mul_pow, norm_L2_sq_eq_integral]
  exact hb

end
end DufetelleMath.Analysis
