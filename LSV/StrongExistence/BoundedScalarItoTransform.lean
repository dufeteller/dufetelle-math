/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumExpectedIto
import LSV.StrongExistence.LocalItoMesh

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LSV

/-- The pathwise Itô identity on a bounded stop follows from the
quadratic and cross compensators of the original and transformed
noise. The first- and second-order clock sums converge in L¹. -/
theorem BoundedScalarItoData.transform_eq_of_compensators
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X : BoundedScalarItoData μ ℱ R L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (N : Icc (0 : ℝ) T → Ω → ℝ) (hN : Martingale N ℱ μ)
    (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hNa : Martingale (fun t ξ => (N t ξ)^2 -
      ∫ r in Ioc 0 t.val,(deriv f (X.state (scalarTimeClamp T hT r) ξ))^2*(X.diff r ξ)^2) ℱ μ)
    (hMN : Martingale (fun t ξ => X.mart t ξ*N t ξ -
      ∫ r in Ioc 0 t.val,deriv f (X.state (scalarTimeClamp T hT r) ξ)*(X.diff r ξ)^2) ℱ μ)
    (Amax : ℝ) (hAmax : 0 ≤ Amax)
    (hA : ∀ᵐ ξ ∂μ,
      Continuous (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,(X.diff r ξ)^2) ∧
      Monotone (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,(X.diff r ξ)^2) ∧
      ∀ t : Icc (0 : ℝ) T, |∫ r in Ioc 0 t.val,(X.diff r ξ)^2| ≤ Amax)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let x := fun r ξ => X.state (scalarTimeClamp T hT r) ξ
    ∀ᵐ ξ ∂μ, f (X.state t ξ)-f (X.state s ξ) = N t ξ-N s ξ +
      ∫ r in Ioc s.val t.val, deriv f (x r ξ)*X.drift r ξ+
        deriv (deriv f) (x r ξ)/2*(X.diff r ξ)^2 := by
  intro x
  let τ := uniformIntervalSubdivision s t hst
  let Δ := fun (Y : Icc (0 : ℝ) T → Ω → ℝ) n k ξ => Y (τ n (k+1)) ξ-Y (τ n k) ξ
  let q := fun r ξ => (X.diff r ξ)^2
  let A := fun (t : Icc (0 : ℝ) T) ξ => ∫ r in Ioc 0 t.val,q r ξ
  let B := fun (t : Icc (0 : ℝ) T) ξ => ∫ r in Ioc 0 t.val,X.drift r ξ
  let Φ := fun t ξ => f (X.state t ξ)
  let G := fun t ξ => deriv f (X.state t ξ)
  let H := fun t ξ => deriv (deriv f) (X.state t ξ)/2
  let P₁ := fun ξ => ∫ r in Ioc s.val t.val, G (scalarTimeClamp T hT r) ξ*X.drift r ξ
  let P₂ := fun ξ => ∫ r in Ioc s.val t.val, H (scalarTimeClamp T hT r) ξ*q r ξ
  let D := fun ξ => Φ t ξ-Φ s ξ-(N t ξ-N s ξ)-(P₁ ξ+P₂ ξ)
  have hf₂ : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) (show ContDiff ℝ (2+1) f from hf)
  have hf₁ : ContDiff ℝ 1 (deriv (deriv f)) :=
    ContDiff.deriv' (n := 1) (show ContDiff ℝ (1+1) (deriv f) from hf₂)
  have hHc : Continuous (fun y => deriv (deriv f) y/2) := hf₁.continuous.div_const _
  have hI (g : ℝ → ℝ) (hg : Continuous g) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (-R) R, |g y| ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.image hg).isBounded.exists_norm_le
    exact ⟨max C 0,le_max_right _ _,fun y hy =>
      (by simpa only [Real.norm_eq_abs] using hC (g y) ⟨y,hy,rfl⟩ : |g y| ≤ C).trans
        (le_max_left _ _)⟩
  obtain ⟨Cf,hCf,hfb⟩ := hI f hf.continuous
  obtain ⟨Cg,hCg,hGb⟩ := hI (deriv f) hf₂.continuous
  obtain ⟨Ch,hCh,hHb⟩ := hI _ hHc
  obtain ⟨Ct,hCt,hTb⟩ := hI (iteratedDeriv 3 f) (ContDiff.continuous_iteratedDeriv' 3 hf)
  have hXm (u : Icc (0 : ℝ) T) : Measurable (X.state u) :=
    X.measurable_state.comp (measurable_const.prodMk measurable_id)
  have hMm (u : Icc (0 : ℝ) T) : Measurable (X.mart u) :=
    ((X.is_mart.stronglyAdapted u).mono (ℱ.le u)).measurable
  have hGa : StronglyAdapted ℱ G := fun u => hf₂.continuous.comp_stronglyMeasurable (X.adapted u)
  have hHa : StronglyAdapted ℱ H := fun u => hHc.comp_stronglyMeasurable (X.adapted u)
  have hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2) :=
    hf₂.continuous.measurable.comp X.measurable_state
  have hHm : Measurable (fun w : Icc (0 : ℝ) T × Ω => H w.1 w.2) :=
    hHc.measurable.comp X.measurable_state
  have hGb : ∀ᵐ ξ ∂μ, ∀ u, |G u ξ| ≤ Cg :=
    X.bound.mono (fun ξ h u => hGb _ (abs_le.mp (h u).1))
  have hHb : ∀ᵐ ξ ∂μ, ∀ u, |H u ξ| ≤ Ch :=
    X.bound.mono (fun ξ h u => hHb _ (abs_le.mp (h u).1))
  have hGc : ∀ᵐ ξ ∂μ, Continuous (G · ξ) :=
    X.continuous_state.mono (fun ξ h => hf₂.continuous.comp h)
  have hHc' : ∀ᵐ ξ ∂μ, Continuous (H · ξ) :=
    X.continuous_state.mono (fun ξ h => hHc.comp h)
  have hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1) := X.measurable_diff.pow_const 2
  have hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 T))) := X.square_diff.integrable_sq
  have hM₂ (u : Icc (0 : ℝ) T) : MemLp (X.mart u) 2 μ :=
    MemLp.of_bound (hMm u).aestronglyMeasurable R
      (X.bound.mono (fun ξ h => by simpa only [Real.norm_eq_abs] using (h u).2))
  have hΦ (u : Icc (0 : ℝ) T) : Integrable (Φ u) μ :=
    (integrable_const Cf).mono' (hf.continuous.measurable.comp (hXm u)).aestronglyMeasurable
      (X.bound.mono (fun ξ h => by simpa only [Real.norm_eq_abs] using hfb _ (abs_le.mp (h u).1)))
  let S := fun (u : Icc (0 : ℝ) T × Ω → ℝ) (v : ℝ → Ω → ℝ) (w : Ω × ℝ) =>
    u (scalarTimeClamp T hT w.2,w.1)*v w.2 w.1
  have hPi (u : Icc (0 : ℝ) T × Ω → ℝ) (v : ℝ → Ω → ℝ) (hu : Measurable u)
      (hv : Integrable (fun w : Ω × ℝ => v w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
      {C : ℝ} (hUb : ∀ᵐ ξ ∂μ, ∀ t, |u (t,ξ)| ≤ C) :
      Integrable (S u v) (μ.prod (volume.restrict (Ioc s.val t.val))) := by
    let ν := μ.prod (volume.restrict (Ioc s.val t.val))
    have hv' : Integrable (fun w : Ω × ℝ => v w.2 w.1) ν :=
      hv.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl))
    have hm : Measurable (fun w : Ω × ℝ => u (scalarTimeClamp T hT w.2,w.1)) :=
      hu.comp (((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
    apply hv'.bdd_mul hm.aestronglyMeasurable
    have hb : ∀ᵐ w : Ω × ℝ ∂ν, ∀ t, |u (t,w.1)| ≤ C :=
      Measure.quasiMeasurePreserving_fst.ae hUb
    filter_upwards [hb] with w h
    simpa only [Real.norm_eq_abs] using h _
  have hP₁ : Integrable P₁ μ := (hPi _ _ hGm X.integrable_drift hGb).integral_prod_left
  have hP₂ : Integrable P₂ μ := (hPi _ _ hHm hqi hHb).integral_prod_left
  let err₀ := fun n k ξ => Δ Φ n k ξ-G (τ n k) ξ*Δ X.state n k ξ-
    H (τ n k) ξ*(Δ X.state n k ξ)^2
  let errors : Fin 6 → ℕ → Ω → ℝ := ![
    fun n ξ => ∑ k ∈ Finset.range (n+1), err₀ n k ξ,
    fun n ξ => (∑ k ∈ Finset.range (n+1),G (τ n k) ξ*Δ X.mart n k ξ)-(N t ξ-N s ξ),
    fun n ξ => (∑ k ∈ Finset.range (n+1),G (τ n k) ξ*Δ B n k ξ)-P₁ ξ,
    fun n ξ => ∑ k ∈ Finset.range (n+1),H (τ n k) ξ*((Δ X.state n k ξ)^2-(Δ X.mart n k ξ)^2),
    fun n ξ => ∑ k ∈ Finset.range (n+1),H (τ n k) ξ*((Δ X.mart n k ξ)^2-Δ A n k ξ),
    fun n ξ => (∑ k ∈ Finset.range (n+1),H (τ n k) ξ*Δ A n k ξ)-P₂ ξ]
  have hAbs (i : Fin 6) : Tendsto (fun n => ∫ ξ, |errors i n ξ| ∂μ) atTop (𝓝 0) := by
    fin_cases i
    · have hc := semimartingale_expected_cubic_mesh_tendsto μ ℱ X.state X.mart hXm X.is_mart
        X.continuous_mart R L hR hL X.bound X.drift_variation s t hst
      apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
        (by simpa only [mul_zero] using hc.const_mul (Ct/6))
      intro n
      have hi (k : ℕ) : Integrable (fun ξ => |Δ X.state n k ξ|^3) μ := by
        apply (integrable_const ((2*R)^3)).mono'
          ((continuous_abs.measurable.comp ((hXm _).sub (hXm _))).pow_const 3).aestronglyMeasurable
        filter_upwards [X.bound] with ξ h
        change ‖|Δ X.state n k ξ|^3‖ ≤ _
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
          linarith only [(h (τ n (k+1))).1,(h (τ n k)).1])) _
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
        ((integrable_finsetSum _ (fun k _ => hi k)).const_mul _)
      filter_upwards [X.bound] with ξ h
      change |∑ k ∈ Finset.range (n+1), err₀ n k ξ| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ =>
        taylor_quadratic_remainder_bound f hf hTb (abs_le.mp (h _).1) (abs_le.mp (h _).1))
    · change Tendsto (fun n => ∫ ξ, |(∑ k ∈ Finset.range (n+1), G (τ n k) ξ*Δ X.mart n k ξ)-
          (N t ξ-N s ξ)| ∂μ) atTop (𝓝 0)
      simpa only [abs_sub_comm] using
        scaled_martingale_mesh_error hT μ ℱ X.mart N G q X.is_mart hN hM₂ hN₂
          X.compensator hNa hMN hqm hqi hGa hGm hGc Cg hGb s t hst
    · exact tendsto_clock_density_sums_L1 hT μ s t hst G X.drift hGm
        X.measurable_drift X.integrable_drift hGc Cg hGb
    · change Tendsto (fun n => ∫ ξ, |∑ k ∈ Finset.range (n+1),
          H (τ n k) ξ*((Δ X.state n k ξ)^2-(Δ X.mart n k ξ)^2)| ∂μ) atTop (𝓝 0)
      simpa only [pow_two] using
        semimartingale_mixed_mesh_variation_L1_tendsto μ X.state X.state X.mart X.mart
          hXm hXm hMm hMm X.continuous_state X.continuous_mart R L hR hL
          (X.bound.mono (fun ξ h u => ⟨(h u).1,(h u).1,(h u).2,(h u).2⟩))
          (X.drift_variation.mono (fun ξ h u v huv => ⟨h u v huv,h u v huv⟩))
          s t hst H (fun u => ((hHa u).mono (ℱ.le u)).measurable) Ch hCh hHb
    · exact weighted_quadratic_mesh_error μ ℱ X.mart A H X.is_mart X.compensator X.continuous_mart
        (hA.mono (fun ξ h => h.1)) hHa (R+Amax+Ch) (by positivity)
        ((X.bound.and (hA.and hHb)).mono (fun ξ h => ⟨h.2.1.2.1,fun u =>
          ⟨(h.1 u).2.trans (by linarith), (h.2.1.2.2 u).trans (by linarith),
            (h.2.2 u).trans (by linarith)⟩⟩)) s t hst
    · exact tendsto_clock_density_sums_L1 hT μ s t hst H q hHm hqm hqi hHc' Ch hHb
  have hLimit : Tendsto (fun n => ∑ i : Fin 6, ∫ ξ, |errors i n ξ| ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hAbs i)
  have hDeq (n : ℕ) : ∀ᵐ ξ ∂μ, D ξ = ∑ i : Fin 6, errors i n ξ := by
    filter_upwards [X.drift_increments] with ξ h
    simp only [errors,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      err₀,Finset.sum_sub_distrib,mul_sub]
    have h1 : (∑ k ∈ Finset.range (n+1), Δ Φ n k ξ) = Φ t ξ-Φ s ξ := by
      rw [Finset.sum_range_sub (fun k => Φ (τ n k) ξ)]
      simp only [τ,uniformIntervalSubdivision_zero,uniformIntervalSubdivision_end]
    have h2 : (∑ k ∈ Finset.range (n+1),G (τ n k) ξ*Δ X.state n k ξ) =
        (∑ k ∈ Finset.range (n+1),G (τ n k) ξ*Δ X.mart n k ξ) +
          ∑ k ∈ Finset.range (n+1),G (τ n k) ξ*Δ B n k ξ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      change G (τ n k) ξ*Δ X.state n k ξ = G (τ n k) ξ*Δ X.mart n k ξ+G (τ n k) ξ*Δ B n k ξ
      have hh : Δ X.state n k ξ = Δ X.mart n k ξ+Δ B n k ξ := h _ _
      rw [hh,mul_add]
    rw [h1,h2]
    dsimp only [D]
    ring
  have hA_i (u : Icc (0 : ℝ) T) : Integrable (A u) μ :=
    (hqi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl u.2.2) le_rfl))).integral_prod_left
  have hB_i (u : Icc (0 : ℝ) T) : Integrable (B u) μ :=
    (X.integrable_drift.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl u.2.2) le_rfl))).integral_prod_left
  have hX₂ (u : Icc (0 : ℝ) T) : MemLp (X.state u) 2 μ :=
    MemLp.of_bound (hXm u).aestronglyMeasurable R
      (X.bound.mono (fun ξ h => by simpa only [Real.norm_eq_abs] using (h u).1))
  have weighted_sum_integrable (F : Icc (0 : ℝ) T → Ω → ℝ) {C : ℝ}
      (hF : StronglyAdapted ℱ F) (hBound : ∀ᵐ ξ ∂μ, ∀ u, |F u ξ| ≤ C)
      (Y : ℕ → ℕ → Ω → ℝ) (hY : ∀ n k, Integrable (Y n k) μ) (n : ℕ) :
      Integrable (fun ξ => ∑ k ∈ Finset.range (n+1),F (τ n k) ξ*Y n k ξ) μ :=
    integrable_finsetSum _ (fun k _ => (hY n k).bdd_mul
      ((hF _).mono (ℱ.le _)).aestronglyMeasurable
      (hBound.mono (fun ξ h => by simpa only [Real.norm_eq_abs] using h (τ n k))))
  have hDX (n k : ℕ) : MemLp (Δ X.state n k) 2 μ := (hX₂ _).sub (hX₂ _)
  have hDM (n k : ℕ) : MemLp (Δ X.mart n k) 2 μ := (hM₂ _).sub (hM₂ _)
  have hE (i : Fin 6) (n : ℕ) : Integrable (errors i n) μ := by
    fin_cases i
    · change Integrable (fun ξ => ∑ k ∈ Finset.range (n+1), err₀ n k ξ) μ
      simp only [err₀,Finset.sum_sub_distrib]
      apply Integrable.sub
      · exact (integrable_finsetSum _ (fun _ _ => (hΦ _).sub (hΦ _))).sub
          (weighted_sum_integrable G hGa hGb (Δ X.state) (fun n k => (hDX n k).integrable (by norm_num)) n)
      · exact weighted_sum_integrable H hHa hHb (fun n k ξ => (Δ X.state n k ξ)^2)
          (fun n k => (hDX n k).integrable_sq) n
    · exact
        (weighted_sum_integrable G hGa hGb (Δ X.mart) (fun n k => (hDM n k).integrable (by norm_num)) n).sub
          ((hN.integrable t).sub (hN.integrable s))
    · exact (weighted_sum_integrable G hGa hGb (Δ B) (fun _ _ => (hB_i _).sub (hB_i _)) n).sub hP₁
    · exact weighted_sum_integrable H hHa hHb
        (fun n k ξ => (Δ X.state n k ξ)^2-(Δ X.mart n k ξ)^2)
        (fun n k => ((hDX n k).integrable_sq).sub ((hDM n k).integrable_sq)) n
    · exact weighted_sum_integrable H hHa hHb (fun n k ξ => (Δ X.mart n k ξ)^2-Δ A n k ξ)
        (fun n k => ((hDM n k).integrable_sq).sub ((hA_i _).sub (hA_i _))) n
    · exact (weighted_sum_integrable H hHa hHb (Δ A) (fun _ _ => (hA_i _).sub (hA_i _)) n).sub hP₂
  have hDi : Integrable D μ :=
    (((hΦ t).sub (hΦ s)).sub ((hN.integrable t).sub (hN.integrable s))).sub (hP₁.add hP₂)
  have hZero : (∫ ξ, |D ξ| ∂μ) = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit (fun n => ?_))
      (integral_nonneg (fun _ => abs_nonneg _))
    rw [← integral_finsetSum _ (fun i _ => (hE i n).abs)]
    exact integral_mono_ae hDi.abs (integrable_finsetSum _ (fun i _ => (hE i n).abs))
      ((hDeq n).mono (fun ξ h => by
        change |D ξ| ≤ ∑ i, |errors i n ξ|
        rw [h]
        exact Finset.abs_sum_le_sum_abs _ _))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hDi.abs).mp hZero,
    (hPi _ _ hGm X.integrable_drift hGb).prod_right_ae,(hPi _ _ hHm hqi hHb).prod_right_ae] with ξ h h₁ h₂
  have hh := abs_eq_zero.mp h
  change Φ t ξ-Φ s ξ-(N t ξ-N s ξ)-(P₁ ξ+P₂ ξ) = 0 at hh
  have he : P₁ ξ+P₂ ξ = ∫ r in Ioc s.val t.val, deriv f (x r ξ)*X.drift r ξ+
      deriv (deriv f) (x r ξ)/2*(X.diff r ξ)^2 := (integral_add h₁ h₂).symm
  rw [← he]
  linarith only [hh]

end LSV
