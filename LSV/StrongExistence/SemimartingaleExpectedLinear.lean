/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairExpectedIncrement
import LSV.StrongExistence.SemimartingaleMeshVariation

/-! The expected first-order mesh term of a continuous semimartingale. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV

/-- The expected predictable first-order increments of a semimartingale
converge to the weighted integral of its drift density. -/
theorem semimartingale_expected_linear_density
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X M : Icc (0 : ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (b : ℝ → Ω → ℝ)
    (hbm : Measurable (fun w : Ω × ℝ => b w.2 w.1))
    (hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hX : ∀ᵐ ω ∂μ, ∀ u v, X v ω-X u ω =
      M v ω-M u ω + ((∫ r in Ioc 0 v.val, b r ω) - ∫ r in Ioc 0 u.val, b r ω))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (hG : StronglyAdapted ℱ G)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hGc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (R : ℝ)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ R) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
      (X (τ n (k+1)) ω-X (τ n k) ω) ∂μ) atTop
      (𝓝 (∫ w : Ω × ℝ, G (scalarTimeClamp T hT w.2) w.1*b w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val)))) := by
  intro τ
  let A := fun (t : Icc (0 : ℝ) T) ω => ∫ r in Ioc 0 t.val, b r ω
  have hAi (u : Icc (0 : ℝ) T) : Integrable (A u) μ :=
    ((hbi.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioc_subset_Ioc le_rfl u.2.2) le_rfl))).integral_prod_left)
  have he (n : ℕ) : (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
      (A (τ n (k+1)) ω-A (τ n k) ω) ∂μ) =
      (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
        (X (τ n (k+1)) ω-X (τ n k) ω) ∂μ) := by
    have h₁ (k : ℕ) : Integrable (fun ω => G (τ n k) ω*(A (τ n (k+1)) ω-A (τ n k) ω)) μ :=
      ((hAi (τ n (k+1))).sub (hAi (τ n k))).bdd_mul
        ((hG (τ n k)).mono (ℱ.le _)).aestronglyMeasurable (hb.mono (fun _ hw => hw _))
    let Z := fun k ω => G (τ n k) ω*(M (τ n (k+1)) ω-M (τ n k) ω)
    have h₂ (k : ℕ) : Integrable (Z k) μ :=
      ((hM.integrable (τ n (k+1))).sub (hM.integrable (τ n k))).bdd_mul
        ((hG (τ n k)).mono (ℱ.le _)).aestronglyMeasurable (hb.mono (fun _ hw => hw _))
    have hz (k : ℕ) : (∫ ω, Z k ω ∂μ) = 0 :=
      integral_predictable_mul_condExp_zero μ ℱ (τ n k) (G (τ n k)) _ (hG _) R
        (hb.mono (fun _ hw => hw _)) ((hM.integrable _).sub (hM.integrable _))
        (martingale_increment_condExp_zero μ ℱ M hM _ _
          (uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k)))
    have hh : (fun ω => ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
          (X (τ n (k+1)) ω-X (τ n k) ω)) =ᵐ[μ]
        fun ω => (∑ k ∈ Finset.range (n+1), Z k ω) +
          ∑ k ∈ Finset.range (n+1), G (τ n k) ω*(A (τ n (k+1)) ω-A (τ n k) ω) := by
      filter_upwards [hX] with ω hw
      simp only [hw,← Finset.sum_add_distrib,mul_add,Z]
      rfl
    rw [integral_congr_ae hh,integral_add (integrable_finsetSum _ (fun k _ => h₂ k))
       (integrable_finsetSum _ (fun k _ => h₁ k)),integral_finsetSum _ (fun k _ => h₂ k)]
    simp only [hz,Finset.sum_const_zero,zero_add]
  exact (tendsto_expected_clock_density_sums hT μ s t hst G b hGm hbm hbi hGc R hb).congr'
    (Eventually.of_forall he)

/-- The expected quadratic terms of the two full increments use the
cross compensator of their martingale parts. -/
theorem semimartingale_pair_expected_mixed_density
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X Y M N : Icc (0 : ℝ) T → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hYc : ∀ᵐ ω ∂μ, Continuous (Y · ω)) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hB : ∀ᵐ ω ∂μ, ∀ t, |X t ω| ≤ R ∧ |Y t ω| ≤ R ∧ |M t ω| ≤ R ∧ |N t ω| ≤ R)
    (hA : ∀ᵐ ω ∂μ, ∀ u v, u ≤ v →
      |(X v ω-X u ω)-(M v ω-M u ω)| ≤ L*(v.val-u.val) ∧
      |(Y v ω-Y u ω)-(N v ω-N u ω)| ≤ L*(v.val-u.val))
    (q : ℝ → Ω → ℝ)
    (hC : Martingale (fun t ω => M t ω*N t ω - ∫ r in Ioc 0 t.val, q r ω) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (hG : StronglyAdapted ℱ G)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hGc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (C : ℝ) (hC₀ : 0 ≤ C)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ C) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
      ((X (τ n (k+1)) ω-X (τ n k) ω)*(Y (τ n (k+1)) ω-Y (τ n k) ω)) ∂μ) atTop
      (𝓝 (∫ w : Ω × ℝ, G (scalarTimeClamp T hT w.2) w.1*q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val)))) := by
  intro τ
  let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ω => Z (τ n (k+1)) ω-Z (τ n k) ω
  have hMm (u : Icc (0 : ℝ) T) : Measurable (M u) :=
    ((hM.stronglyMeasurable u).mono (ℱ.le u)).measurable
  have hNm (u : Icc (0 : ℝ) T) : Measurable (N u) :=
    ((hN.stronglyMeasurable u).mono (ℱ.le u)).measurable
  have hM₂ (u : Icc (0 : ℝ) T) : MemLp (M u) 2 μ :=
    MemLp.of_bound (hMm u).aestronglyMeasurable R
      (hB.mono (fun _ hw => by simpa only [Real.norm_eq_abs] using (hw u).2.2.1))
  have hN₂ (u : Icc (0 : ℝ) T) : MemLp (N u) 2 μ :=
    MemLp.of_bound (hNm u).aestronglyMeasurable R
      (hB.mono (fun _ hw => by simpa only [Real.norm_eq_abs] using (hw u).2.2.2))
  have h₁ := martingale_pair_expected_mixed_density hT μ ℱ M N q hM hN hC hM₂ hN₂
    hqm hqi s t hst G hG hGm hGc C hb
  have h₂ := semimartingale_mixed_mesh_variation_tendsto μ X Y M N hXm hYm hMm hNm
    hYc hMc R L hR hL hB hA s t hst G
    (fun u => hGm.comp (measurable_const.prodMk measurable_id)) C hC₀
    (by simpa only [Real.norm_eq_abs] using hb)
  have he (n : ℕ) :
      (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*(Δ M n k ω*Δ N n k ω) ∂μ) +
        (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
          (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω) ∂μ) =
      (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*(Δ X n k ω*Δ Y n k ω) ∂μ) := by
    have hZ (Z W : Icc (0 : ℝ) T → Ω → ℝ)
        (hZ : ∀ u, Measurable (Z u)) (hW : ∀ u, Measurable (W u))
        (hz : ∀ᵐ ω ∂μ, ∀ u, |Z u ω| ≤ R ∧ |W u ω| ≤ R) (k : ℕ) :
        Integrable (fun ω => G (τ n k) ω*(Δ Z n k ω*Δ W n k ω)) μ := by
      have hi : Integrable (fun ω => Δ Z n k ω*Δ W n k ω) μ := by
        apply (integrable_const ((2*R)*(2*R))).mono'
          (((hZ _).sub (hZ _)).mul ((hW _).sub (hW _))).aestronglyMeasurable
        filter_upwards [hz] with ω hw
        change ‖Δ Z n k ω*Δ W n k ω‖ ≤ _
        rw [Real.norm_eq_abs,abs_mul]
        apply mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · exact (abs_sub _ _).trans (by linarith [(hw (τ n (k+1))).1,(hw (τ n k)).1])
        · exact (abs_sub _ _).trans (by linarith [(hw (τ n (k+1))).2,(hw (τ n k)).2])
      exact hi.bdd_mul ((hG (τ n k)).mono (ℱ.le _)).aestronglyMeasurable (hb.mono (fun _ hw => hw _))
    let P := fun k ω => G (τ n k) ω*(Δ M n k ω*Δ N n k ω)
    let Q := fun k ω => G (τ n k) ω*(Δ X n k ω*Δ Y n k ω)
    have hP (k : ℕ) : Integrable (P k) μ := hZ M N hMm hNm (hB.mono (fun _ hw u => (hw u).2.2)) k
    have hQ (k : ℕ) : Integrable (Q k) μ := hZ X Y hXm hYm
      (hB.mono (fun _ hw u => ⟨(hw u).1,(hw u).2.1⟩)) k
    change (∫ ω, ∑ k ∈ Finset.range (n+1), P k ω ∂μ) +
      (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
          (Δ X n k ω*Δ Y n k ω-Δ M n k ω*Δ N n k ω) ∂μ) =
      (∫ ω, ∑ k ∈ Finset.range (n+1), Q k ω ∂μ)
    simp_rw [mul_sub]
    change (∫ ω, ∑ k ∈ Finset.range (n+1), P k ω ∂μ) +
      (∫ ω, ∑ k ∈ Finset.range (n+1), (Q k ω-P k ω) ∂μ) =
      (∫ ω, ∑ k ∈ Finset.range (n+1), Q k ω ∂μ)
    simp_rw [Finset.sum_sub_distrib]
    rw [integral_sub (integrable_finsetSum _ (fun k _ => hQ k)) (integrable_finsetSum _ (fun k _ => hP k))]
    ring
  simpa only [add_zero] using ((h₁.add h₂).congr' (Eventually.of_forall he))

end LSV
