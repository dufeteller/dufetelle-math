/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ContinuousMartingaleTaylorRemainder

/-! Continuity and bounded variation estimates on the deterministic
mesh used by the expected Itô calculation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- On the uniform mesh, the largest increment of a bounded continuous
process goes to zero in expectation. -/
theorem continuous_bounded_expected_max_mesh_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Icc (0 : ℝ) T → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂μ, Continuous (X · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R) (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ‖fun k : Fin (n+1) => X (τ n (k+1)) ω-X (τ n k) ω‖ ∂μ)
      atTop (𝓝 0) := by
  intro τ
  let e := fun n ω => ‖fun k : Fin (n+1) => X (τ n (k+1)) ω-X (τ n k) ω‖
  have hm' (n : ℕ) : Measurable (e n) :=
    (Measurable.of_eval (fun k : Fin (n+1) => (hm _).sub (hm _))).norm
  have hb' (n : ℕ) : ∀ᵐ ω ∂μ, e n ω ≤ 2*R := by
    filter_upwards [hb] with ω hw
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hw (τ n (k+1)),hw (τ n k)])
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => e n ω) atTop (𝓝 0) := by
    filter_upwards [hc] with ω hω
    have hu := CompactSpace.uniformContinuous_of_continuous hω
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨a,ha,hua⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (uniform_mesh_tendsto_zero (t.1-s.1)) a ha
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    apply (pi_norm_lt_iff hε).mpr
    intro k
    have hd : dist (τ n (k+1)) (τ n k) < a := by
      change |(τ n (k+1)).1-(τ n k).1| < a
      rw [uniformIntervalSubdivision_cell s t hst n k k.2]
      simpa only [Real.dist_eq,sub_zero] using hN n hn
    simpa only [Real.norm_eq_abs,Real.dist_eq] using hua hd
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (fun _ => 2*R) (fun n => (hm' n).aestronglyMeasurable) (integrable_const _)
    (fun n => (hb' n).mono (fun ω hw => by
      rw [Real.norm_of_nonneg (show 0 ≤ e n ω from norm_nonneg _)]
      exact hw))
    ht
  simpa only [integral_zero] using h

/-- A Lipschitz finite-variation part has vanishing sum of cubic
increments on the same deterministic mesh. -/
theorem lipschitz_expected_cubic_mesh_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Icc (0 : ℝ) T → Ω → ℝ) (hm : ∀ t, Measurable (A t))
    (K : ℝ) (hK : 0 ≤ K) (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |A v ω-A u ω| ≤ K*(v.val-u.val))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), |A (τ n (k+1)) ω-A (τ n k) ω|^3 ∂μ)
      atTop (𝓝 0) := by
  intro τ
  let Δ := t.val-s.val
  let d := fun n : ℕ => Δ/(n+1)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hst
  have hd (n : ℕ) : 0 ≤ d n := div_nonneg hΔ (by positivity)
  have hτ (n : ℕ) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hterm (n k : ℕ) (hk : k < n+1) :
      ∀ᵐ ω ∂μ, |A (τ n (k+1)) ω-A (τ n k) ω| ≤ K*d n := by
    filter_upwards [hA] with ω hw
    simpa only [τ,d,Δ,uniformIntervalSubdivision_cell s t hst n k hk]
      using hw (τ n k) (τ n (k+1)) (hτ n (Nat.le_succ k))
  have hmean (n : ℕ) : (∫ ω, ∑ k ∈ Finset.range (n+1), |A (τ n (k+1)) ω-A (τ n k) ω|^3 ∂μ) ≤
      K^3*Δ*(d n)^2 := by
    have hbound (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        ∀ᵐ ω ∂μ, |A (τ n (k+1)) ω-A (τ n k) ω|^3 ≤ (K*d n)^3 :=
      (hterm n k (Finset.mem_range.mp hk)).mono (fun _ hw =>
        pow_le_pow_left₀ (abs_nonneg _) hw 3)
    have hi (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        Integrable (fun ω => |A (τ n (k+1)) ω-A (τ n k) ω|^3) μ :=
      (integrable_const ((K*d n)^3)).mono'
        ((continuous_abs.measurable.comp ((hm _).sub (hm _))).pow_const 3).aestronglyMeasurable
        ((hbound k hk).mono (fun ω hw => by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact hw))
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1), (K*d n)^3 :=
        Finset.sum_le_sum (fun k hk =>
          (integral_mono_ae (hi k hk) (integrable_const _) (hbound k hk)).trans_eq (by simp))
      _ = _ := by
        have hd' : ((n : ℝ)+1)*d n = Δ := by
          dsimp only [d]
          field_simp
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
        calc
          _ = K^3*(((n : ℝ)+1)*d n)*(d n)^2 := by ring
          _ = _ := by rw [hd']
  have hd₀ : Tendsto d atTop (𝓝 0) := uniform_mesh_tendsto_zero Δ
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg
    (fun _ _ => pow_nonneg (abs_nonneg _) _))) hmean
    (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      (hd₀.pow 2).const_mul (K^3*Δ))

/-- The expected weighted mixed sums are unchanged in the limit when
the two Lipschitz finite-variation increments are removed. -/
private theorem semimartingale_mixed_mesh_variation_tendsto_aux
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y M N : Icc (0 : ℝ) T → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hMm : ∀ t, Measurable (M t)) (hNm : ∀ t, Measurable (N t))
    (hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |Y t ω| ≤ R ∧ |M t ω| ≤ R ∧ |N t ω| ≤ R)
    (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |(X v ω-X u ω)-(M v ω-M u ω)| ≤ L*(v.val-u.val) ∧
      |(Y v ω-Y u ω)-(N v ω-N u ω)| ≤ L*(v.val-u.val))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (W : Icc (0 : ℝ) T → Ω → ℝ) (hWm : ∀ t, Measurable (W t))
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ᵐ ω ∂μ, ∀ u, |W u ω| ≤ C) :
    let τ := uniformIntervalSubdivision s t hst
    let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
    (Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), W (τ n k) ω*
      (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω) ∂μ) atTop (𝓝 0)) ∧
    (Tendsto (fun n => ∫ ω, |∑ k ∈ Finset.range (n+1), W (τ n k) ω*
      (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω)| ∂μ) atTop (𝓝 0)) := by
  intro τ Δ
  let length := t.val-s.val
  let step := fun n : ℕ => length/(n+1)
  let e := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n ω => ‖fun k : Fin (n+1) => Δ Z n k ω‖
  let err := fun n k ω => W (τ n k) ω*(Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω)
  have he (Z : Icc (0 : ℝ) T → Ω → ℝ) (n k : ℕ) (hk : k < n+1) (ω : Ω) :
      |Δ Z n k ω| ≤ e Z n ω := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin (n+1) => Δ Z n j ω) ⟨k,hk⟩
  have em (Z : Icc (0 : ℝ) T → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) (n : ℕ) :
      Measurable (e Z n) := (Measurable.of_eval (fun k : Fin (n+1) => (hZ _).sub (hZ _))).norm
  have ei (Z : Icc (0 : ℝ) T → Ω → ℝ) (hZ : ∀ t, Measurable (Z t))
      (hbZ : ∀ᵐ ω ∂μ, ∀ t, |Z t ω| ≤ R) (n : ℕ) : Integrable (e Z n) μ := by
    apply (integrable_const (2*R)).mono' (em Z hZ n).aestronglyMeasurable
    filter_upwards [hbZ] with ω hw
    rw [Real.norm_of_nonneg (show 0 ≤ e Z n ω from norm_nonneg _)]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hw (τ n (k+1)),hw (τ n k)])
  have hY := hb.mono (fun _ hw u => (hw u).2.1)
  have hM := hb.mono (fun _ hw u => (hw u).2.2.1)
  have hd (n : ℕ) : 0 ≤ step n := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  have hi (n k : ℕ) : Integrable (err n k) μ := by
    have hm (Z : Icc (0 : ℝ) T → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) :
        Measurable (Δ Z n k) := (hZ _).sub (hZ _)
    apply (integrable_const (C*((2*R)*(2*R)+(2*R)*(2*R)))).mono'
      ((hWm _).mul (((hm X hXm).mul (hm Y hYm)).sub ((hm M hMm).mul (hm N hNm)))).aestronglyMeasurable
    filter_upwards [hb,hW] with ω hr hw
    have hZ (Z : Icc (0 : ℝ) T → Ω → ℝ) (hz : ∀ u, |Z u ω| ≤ R) :
        |Δ Z n k ω| ≤ 2*R := (abs_sub _ _).trans (by linarith [hz (τ n (k+1)),hz (τ n k)])
    change ‖W (τ n k) ω*(Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hw _) ((abs_sub _ _).trans (by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (hZ X (fun u => (hr u).1)) (hZ Y (fun u => (hr u).2.1)) (abs_nonneg _) (by positivity))
        (mul_le_mul (hZ M (fun u => (hr u).2.2.1)) (hZ N (fun u => (hr u).2.2.2)) (abs_nonneg _) (by positivity))))
      (abs_nonneg _) hC
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ,
      |∑ k ∈ Finset.range (n+1), err n k ω| ≤ C*L*length*(e Y n ω+e M n ω) := by
    filter_upwards [hW,hA] with ω hw ha
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        |err n k ω| ≤ C*L*step n*(e Y n ω+e M n ω) := by
      have hk' := Finset.mem_range.mp hk
      have h := ha (τ n k) (τ n (k+1)) (uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k))
      change |Δ X n k ω-Δ M n k ω| ≤ L*((τ n (k+1)).val-(τ n k).val) ∧
        |Δ Y n k ω-Δ N n k ω| ≤ L*((τ n (k+1)).val-(τ n k).val) at h
      rw [uniformIntervalSubdivision_cell s t hst n k hk'] at h
      have hxy : Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω =
          (Δ X n k ω-Δ M n k ω)*Δ Y n k ω+
            (Δ Y n k ω-Δ N n k ω)*Δ M n k ω := by ring
      rw [show err n k ω = W (τ n k) ω*_ from rfl,hxy,abs_mul]
      refine (mul_le_mul (hw _) (abs_add_le ..) (abs_nonneg _) hC).trans ?_
      have hP₁ : |(Δ X n k ω-Δ M n k ω)*Δ Y n k ω| ≤ L*step n*e Y n ω := by
        rw [abs_mul]
        exact mul_le_mul h.1 (he Y n k hk' ω) (abs_nonneg _) (mul_nonneg hL (hd _))
      have hP₂ : |(Δ Y n k ω-Δ N n k ω)*Δ M n k ω| ≤ L*step n*e M n ω := by
        rw [abs_mul]
        exact mul_le_mul h.2 (he M n k hk' ω) (abs_nonneg _) (mul_nonneg hL (hd _))
      exact (mul_le_mul_of_nonneg_left (add_le_add hP₁ hP₂) hC).trans_eq (by ring)
    refine (Finset.sum_le_sum hcell).trans_eq ?_
    have hn : ((n : ℝ)+1)*step n = length := by dsimp only [step]; field_simp
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    calc
      _ = C*L*(((n : ℝ)+1)*step n)*(e Y n ω+e M n ω) := by ring
      _ = _ := by rw [hn]
  have hlim := (continuous_bounded_expected_max_mesh_increment_tendsto μ Y hYm hYc R hR hY s t hst).add
    (continuous_bounded_expected_max_mesh_increment_tendsto μ M hMm hMc R hR hM s t hst)
  have hAbs : Tendsto (fun n => ∫ ω, |∑ k ∈ Finset.range (n+1), err n k ω| ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _
      (by simpa only [add_zero,mul_zero] using hlim.const_mul (C*L*length))
    intro n
    calc
      _ ≤ ∫ ω, C*L*length*(e Y n ω+e M n ω) ∂μ :=
        integral_mono_ae (integrable_finsetSum _ (fun k _ => hi n k)).abs
          (((ei Y hYm hY n).add (ei M hMm hM n)).const_mul _) (hbound n)
      _ = _ := by rw [integral_const_mul,integral_add (ei Y hYm hY n) (ei M hMm hM n)]
  refine ⟨?_,hAbs⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hAbs
  intro n
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := μ) (fun ω => ∑ k ∈ Finset.range (n+1), err n k ω)

/-- The weighted expectation of replacing full increments by their
martingale increments tends to zero. -/
theorem semimartingale_mixed_mesh_variation_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y M N : Icc (0 : ℝ) T → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hMm : ∀ t, Measurable (M t)) (hNm : ∀ t, Measurable (N t))
    (hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |Y t ω| ≤ R ∧ |M t ω| ≤ R ∧ |N t ω| ≤ R)
    (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |(X v ω-X u ω)-(M v ω-M u ω)| ≤ L*(v.val-u.val) ∧
      |(Y v ω-Y u ω)-(N v ω-N u ω)| ≤ L*(v.val-u.val))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (W : Icc (0 : ℝ) T → Ω → ℝ) (hWm : ∀ t, Measurable (W t))
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ᵐ ω ∂μ, ∀ u, |W u ω| ≤ C) :
    let τ := uniformIntervalSubdivision s t hst
    let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), W (τ n k) ω*
      (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω) ∂μ) atTop (𝓝 0) :=
  (semimartingale_mixed_mesh_variation_tendsto_aux μ X Y M N hXm hYm hMm hNm hYc hMc
    R L hR hL hb hA s t hst W hWm C hC hW).1

/-- The weighted cross variation of the full increments differs from its
martingale counterpart by a term tending to zero in L¹. -/
theorem semimartingale_mixed_mesh_variation_L1_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y M N : Icc (0 : ℝ) T → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hMm : ∀ t, Measurable (M t)) (hNm : ∀ t, Measurable (N t))
    (hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |Y t ω| ≤ R ∧ |M t ω| ≤ R ∧ |N t ω| ≤ R)
    (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |(X v ω-X u ω)-(M v ω-M u ω)| ≤ L*(v.val-u.val) ∧
      |(Y v ω-Y u ω)-(N v ω-N u ω)| ≤ L*(v.val-u.val))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (W : Icc (0 : ℝ) T → Ω → ℝ) (hWm : ∀ t, Measurable (W t))
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ᵐ ω ∂μ, ∀ u, |W u ω| ≤ C) :
    let τ := uniformIntervalSubdivision s t hst
    let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
    Tendsto (fun n => ∫ ω, |∑ k ∈ Finset.range (n+1), W (τ n k) ω*
      (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω)| ∂μ) atTop (𝓝 0) :=
  (semimartingale_mixed_mesh_variation_tendsto_aux μ X Y M N hXm hYm hMm hNm hYc hMc
    R L hR hL hb hA s t hst W hWm C hC hW).2

/-- The expected cubic mesh bound transfers to the sum of the
absolute increments of two bounded continuous processes. -/
theorem sum_abs_cubic_mesh_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Icc (0 : ℝ) T → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |Y t ω| ≤ R)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
    (Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), |Δ X n k ω|^3 ∂μ) atTop (𝓝 0)) →
    (Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), |Δ Y n k ω|^3 ∂μ) atTop (𝓝 0)) →
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), (|Δ X n k ω|+|Δ Y n k ω|)^3 ∂μ)
      atTop (𝓝 0) := by
  intro τ Δ hXt hYt
  have hcube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a+b)^3 ≤ 4*(a^3+b^3) := by
    nlinarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  have hXm (n k : ℕ) : Measurable (fun ω => |Δ X n k ω|) :=
    continuous_abs.measurable.comp ((hX _).sub (hX _))
  have hYm (n k : ℕ) : Measurable (fun ω => |Δ Y n k ω|) :=
    continuous_abs.measurable.comp ((hY _).sub (hY _))
  have hB (n k : ℕ) : ∀ᵐ ω ∂μ, |Δ X n k ω| ≤ 2*R ∧ |Δ Y n k ω| ≤ 2*R := by
    filter_upwards [hb] with ω hw
    exact ⟨(abs_sub _ _).trans (by linarith [(hw (τ n (k+1))).1,(hw (τ n k)).1]),
      (abs_sub _ _).trans (by linarith [(hw (τ n (k+1))).2,(hw (τ n k)).2])⟩
  have hi {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
      (h : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ B) : Integrable (fun ω => f ω^3) μ := by
    apply (integrable_const (B^3)).mono' (hf.pow_const 3).aestronglyMeasurable
    filter_upwards [h] with ω hw
    rw [Real.norm_of_nonneg (pow_nonneg hw.1 _)]
    exact pow_le_pow_left₀ hw.1 hw.2 _
  have hx (n k : ℕ) := hi (hXm n k) ((hB n k).mono (fun _ hw => ⟨abs_nonneg _,hw.1⟩))
  have hy (n k : ℕ) := hi (hYm n k) ((hB n k).mono (fun _ hw => ⟨abs_nonneg _,hw.2⟩))
  have hz (n k : ℕ) := hi ((hXm n k).add (hYm n k))
    ((hB n k).mono (fun _ hw => ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),add_le_add hw.1 hw.2⟩))
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg
    (fun _ _ => pow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))) _
    (by simpa only [add_zero,mul_zero] using (hXt.add hYt).const_mul 4)
  intro n
  calc
    _ ≤ ∫ ω, 4*((∑ k ∈ Finset.range (n+1), |Δ X n k ω|^3) +
        (∑ k ∈ Finset.range (n+1), |Δ Y n k ω|^3)) ∂μ := by
      refine integral_mono (integrable_finsetSum _ (fun k _ => hz n k))
        (((integrable_finsetSum _ (fun k _ => hx n k)).add
          (integrable_finsetSum _ (fun k _ => hy n k))).const_mul _) ?_
      intro ω
      change (∑ k ∈ Finset.range (n+1), (|Δ X n k ω|+|Δ Y n k ω|)^3) ≤
        4*((∑ k ∈ Finset.range (n+1), |Δ X n k ω|^3)+(∑ k ∈ Finset.range (n+1), |Δ Y n k ω|^3))
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => hcube (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_finsetSum _ (fun k _ => hx n k))
        (integrable_finsetSum _ (fun k _ => hy n k))]

/-- The expected cubic variation vanishes for a bounded continuous
martingale plus a drift whose increments are Lipschitz in time. -/
theorem semimartingale_expected_cubic_mesh_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X M : Icc (0 : ℝ) T → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hM : Martingale M ℱ μ)
    (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |M t ω| ≤ R)
    (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |(X v ω-X u ω)-(M v ω-M u ω)| ≤ K*(v.val-u.val))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), |X (τ n (k+1)) ω-X (τ n k) ω|^3 ∂μ)
      atTop (𝓝 0) := by
  intro τ
  let A := fun u ω => X u ω-M u ω
  let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
  have hMm (u : Icc (0 : ℝ) T) : Measurable (M u) :=
    ((hM.stronglyMeasurable u).mono (ℱ.le u)).measurable
  have hAm (u : Icc (0 : ℝ) T) : Measurable (A u) := (hX u).sub (hMm u)
  have he (u v : Icc (0 : ℝ) T) (ω : Ω) : A v ω-A u ω =
      (X v ω-X u ω)-(M v ω-M u ω) := by dsimp [A]; ring
  have hAt := lipschitz_expected_cubic_mesh_tendsto μ A hAm K hK
    (hA.mono (fun ω hw u v huv => by rw [he]; exact hw u v huv)) s t hst
  have hMt := bounded_continuous_martingale_cubic_partitions μ ℱ M hM hMc R hR
    (hb.mono (fun _ hw u => (hw u).2)) s t hst
  have hAb : ∀ᵐ ω ∂μ, ∀ u, |M u ω| ≤ 2*R ∧ |A u ω| ≤ 2*R := by
    filter_upwards [hb] with ω hw u
    exact ⟨(hw u).2.trans (by linarith),
      (abs_sub _ _).trans (by linarith [(hw u).1,(hw u).2])⟩
  have hlim := sum_abs_cubic_mesh_tendsto μ M A hMm hAm (2*R) (by positivity) hAb s t hst hMt hAt
  have hm (Z : Icc (0 : ℝ) T → Ω → ℝ) (hZ : ∀ u, Measurable (Z u)) (n k : ℕ) :
      Measurable (fun ω => |Δ Z n k ω|) := continuous_abs.measurable.comp ((hZ _).sub (hZ _))
  have hi {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
      (h : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ B) : Integrable (fun ω => f ω^3) μ := by
    apply (integrable_const (B^3)).mono' (hf.pow_const 3).aestronglyMeasurable
    filter_upwards [h] with ω hw
    rw [Real.norm_of_nonneg (pow_nonneg hw.1 _)]
    exact pow_le_pow_left₀ hw.1 hw.2 _
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg
    (fun _ _ => pow_nonneg (abs_nonneg _) _))) _ hlim
  intro n
  have i₁ (k : ℕ) : Integrable (fun ω => |Δ X n k ω|^3) μ := by
    apply hi (hm X hX n k) (B := 2*R)
    filter_upwards [hb] with ω hw
    exact ⟨abs_nonneg _,(abs_sub _ _).trans (by linarith [(hw (τ n (k+1))).1,(hw (τ n k)).1])⟩
  have i₂ (k : ℕ) : Integrable (fun ω => (|Δ M n k ω|+|Δ A n k ω|)^3) μ := by
    apply hi ((hm M hMm n k).add (hm A hAm n k)) (B := 8*R)
    filter_upwards [hAb] with ω hw
    exact ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), (add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by
      linarith [(hw (τ n (k+1))).1,(hw (τ n k)).1,(hw (τ n (k+1))).2,(hw (τ n k)).2])⟩
  refine integral_mono (integrable_finsetSum _ (fun k _ => i₁ k))
    (integrable_finsetSum _ (fun k _ => i₂ k)) (fun ω => ?_)
  apply Finset.sum_le_sum
  intro k _
  change |Δ X n k ω|^3 ≤ (|Δ M n k ω|+|Δ A n k ω|)^3
  have hx : Δ X n k ω = Δ M n k ω+Δ A n k ω := by dsimp [Δ,A]; ring
  rw [hx]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) _

end LSV
