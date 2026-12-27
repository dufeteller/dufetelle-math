/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Foundations.MeasureTheory.DensityRootConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging a probability coordinate is an L² contraction. -/

open MeasureTheory
open scoped InnerProductSpace

namespace DufetelleMath.Analysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]

private theorem fibre_integral_memLp_norm (u : Lp ℝ 2 (μ.prod ν)) :
    ∃ h : MemLp (fun x => ∫ y, u (x,y) ∂ν) 2 μ,
      ‖h.toLp (fun x => ∫ y, u (x,y) ∂ν)‖ ≤ ‖u‖ := by
  have mi := Lp.memLp u
  have i₁ : Integrable u (μ.prod ν) := mi.integrable (by norm_num)
  have i₂ := mi.integrable_sq
  have iAvg := i₁.integral_prod_left
  have iSq := i₂.integral_prod_left
  have jensen : ∀ᵐ x ∂μ, (∫ y, u (x,y) ∂ν) ^ 2 ≤ ∫ y, (u (x,y)) ^ 2 ∂ν := by
    filter_upwards [i₁.prod_right_ae,i₂.prod_right_ae] with x hx hx₂
    exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2 : ℕ) by decide)).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => trivial) hx hx₂
  have iAvgSq : Integrable (fun x => (∫ y, u (x,y) ∂ν) ^ 2) μ :=
    iSq.mono' (iAvg.aestronglyMeasurable.pow 2)
      (jensen.mono fun x h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (∫ y, u (x,y) ∂ν))]
        exact h)
  have ml := (memLp_two_iff_integrable_sq iAvg.aestronglyMeasurable).2 iAvgSq
  refine ⟨ml, ?_⟩
  have h := integral_mono_ae iAvgSq iSq jensen
  rw [← integral_prod _ i₂, ← LSV.real_L2_norm_sq mi, Lp.toLp_coeFn, ← LSV.real_L2_norm_sq ml] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Integrating one probability coordinate of a Bochner class gives a bounded
linear map of norm at most one. -/
noncomputable def l2FibreIntegral : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ := by
  let P (u : Lp ℝ 2 (μ.prod ν)) := (fibre_integral_memLp_norm u).choose.toLp (fun x => ∫ y, u (x,y) ∂ν)
  have aeP (u : Lp ℝ 2 (μ.prod ν)) : P u =ᵐ[μ] fun x => ∫ y, u (x,y) ∂ν := MemLp.coeFn_toLp _
  let L : Lp ℝ 2 (μ.prod ν) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := P
      map_add' := fun u v => by
        apply Lp.ext
        have hu : Integrable u (μ.prod ν) := (Lp.memLp u).integrable (by norm_num)
        have hv : Integrable v (μ.prod ν) := (Lp.memLp v).integrable (by norm_num)
        filter_upwards [aeP (u + v), aeP u, aeP v, Lp.coeFn_add (P u) (P v),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v), hu.prod_right_ae, hv.prod_right_ae] with x h₁ h₂ h₃ h₄ hab hU hV
        rw [h₁,h₄]
        change (∫ y, (u + v) (x,y) ∂ν) = (P u) x + (P v) x
        rw [h₂,h₃]
        calc
          _ = ∫ y, u (x,y) + v (x,y) ∂ν := integral_congr_ae hab
          _ = _ := integral_add hU hV
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [aeP (c • u), aeP u, Lp.coeFn_smul c (P u),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ hab
        change (P (c • u)) x = (c • P u) x
        rw [h₁,h₃]
        change (∫ y, (c • u) (x,y) ∂ν) = c • (P u) x
        rw [h₂]
        calc
          _ = ∫ y, c • u (x,y) ∂ν := integral_congr_ae hab
          _ = _ := integral_smul c _ }
  refine L.mkContinuous 1 (fun u => ?_)
  change ‖P u‖ ≤ 1 * ‖u‖
  simpa only [one_mul] using (fibre_integral_memLp_norm u).choose_spec

/-- The bounded map is represented by fibre integration almost everywhere. -/
theorem l2FibreIntegral_coe (u : Lp ℝ 2 (μ.prod ν)) :
    l2FibreIntegral u =ᵐ[μ] fun x => ∫ y, u (x,y) ∂ν :=
  MemLp.coeFn_toLp (fibre_integral_memLp_norm u).choose

/-- Integration of the probability coordinate is a contraction. -/
theorem norm_l2FibreIntegral_le_one : ‖(l2FibreIntegral : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact (fibre_integral_memLp_norm u).choose_spec

/-- Fibre averaging followed by lift to the product. -/
noncomputable def l2FibreProjection : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  ((Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (μ := μ) (ν := ν))).toContinuousLinearMap).comp
    l2FibreIntegral

/-- The lifted averaging operator is represented by the same fibre integral
at every retained coordinate, almost everywhere on the product. -/
theorem l2FibreProjection_coe (u : Lp ℝ 2 (μ.prod ν)) :
    l2FibreProjection u =ᵐ[μ.prod ν] fun z => ∫ y, u (z.1,y) ∂ν := by
  let h := measurePreserving_fst (μ := μ) (ν := ν)
  change Lp.compMeasurePreserving Prod.fst h (l2FibreIntegral u) =ᵐ[μ.prod ν] _
  exact (Lp.coeFn_compMeasurePreserving (l2FibreIntegral u) h).trans (h.quasiMeasurePreserving.ae_eq_comp (l2FibreIntegral_coe u))

/-- The lifted averaging operator is an L² contraction. -/
theorem norm_l2FibreProjection_le_one : ‖(l2FibreProjection : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 (μ.prod ν))‖ ≤ 1 := by
  unfold l2FibreProjection
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) norm_l2FibreIntegral_le_one
    (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]

/-- Pairing a lifted fibre average against a function equals pairing the
averages of both functions on the retained coordinate. -/
theorem inner_l2FibreProjection_left (u v : Lp ℝ 2 (μ.prod ν)) :
    ⟪l2FibreProjection u, v⟫_ℝ = ⟪l2FibreIntegral u, l2FibreIntegral v⟫_ℝ := by
  have i : Integrable (fun z : X × Y => l2FibreProjection u z * v z) (μ.prod ν) := by
    apply (L2.integrable_inner (l2FibreProjection u) v).congr
    exact ae_of_all _ fun z => Real.inner_apply _ _
  have h : (fun z : X × Y => l2FibreProjection u z * v z) =ᵐ[μ.prod ν]
      fun z => (∫ y, u (z.1, y) ∂ν) * v z := by
    filter_upwards [l2FibreProjection_coe u] with z hz
    rw [hz]
  simp only [L2.inner_def, Real.inner_apply]
  calc
    (∫ z, l2FibreProjection u z * v z ∂μ.prod ν) =
        ∫ z : X × Y, (∫ y, u (z.1, y) ∂ν) * v z ∂μ.prod ν :=
      integral_congr_ae h
    _ = ∫ x, ∫ y, (∫ s, u (x, s) ∂ν) * v (x, y) ∂ν ∂μ :=
      integral_prod _ (i.congr h)
    _ = ∫ x, l2FibreIntegral u x * l2FibreIntegral v x ∂μ := by
      apply integral_congr_ae
      filter_upwards [l2FibreIntegral_coe u, l2FibreIntegral_coe v] with x hu hv
      rw [hu, hv, integral_const_mul]

/-- The lifted fibre average is symmetric for the real L² pairing. -/
theorem inner_l2FibreProjection_eq_inner (u v : Lp ℝ 2 (μ.prod ν)) :
    ⟪l2FibreProjection u, v⟫_ℝ = ⟪u, l2FibreProjection v⟫_ℝ := by
  calc
    _ = ⟪l2FibreIntegral u, l2FibreIntegral v⟫_ℝ := inner_l2FibreProjection_left u v
    _ = ⟪l2FibreIntegral v, l2FibreIntegral u⟫_ℝ := real_inner_comm _ _
    _ = ⟪l2FibreProjection v, u⟫_ℝ := (inner_l2FibreProjection_left v u).symm
    _ = _ := real_inner_comm _ _

/-- Averaging again keeps a lifted fibre average unchanged. -/
theorem l2FibreProjection_idempotent (u : Lp ℝ 2 (μ.prod ν)) :
    l2FibreProjection (l2FibreProjection u) = l2FibreProjection u := by
  have h : ∀ᵐ x ∂μ, (∫ y, l2FibreProjection u (x,y) ∂ν) = ∫ y, u (x,y) ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod (l2FibreProjection_coe u)] with x hx
    calc
      _ = ∫ _y, (∫ y, u (x,y) ∂ν) ∂ν := integral_congr_ae hx
      _ = _ := by simp
  have h' := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp h
  apply Lp.ext
  exact (l2FibreProjection_coe (l2FibreProjection u)).trans (h'.trans (l2FibreProjection_coe u).symm)

end DufetelleMath.Analysis
