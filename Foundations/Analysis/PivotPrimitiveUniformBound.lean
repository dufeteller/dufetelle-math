/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.VectorPrimitiveAbsoluteContinuity
import Foundations.Analysis.FixedPivotEmbedding

/-! Uniform bounds for regularized pivot primitives. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.Analysis

/-- The evaluated pairing of a square-integrable state and dual field is
integrable and satisfies the product of their two Bochner norms. -/
theorem integral_abs_dual_pairing_le_L2 {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Lp E 2 μ) (w : Lp (E →L[ℝ] ℝ) 2 μ) :
    Integrable (fun z => |w z (u z)|) μ ∧
    (∫ z, |w z (u z)| ∂μ) ≤ ‖u‖*‖w‖ := by
  let m := (Lp.memLp u).norm
  let n := (Lp.memLp w).norm
  let M := m.toLp (fun z => ‖u z‖)
  let N := n.toLp (fun z => ‖w z‖)
  have hM : ‖M‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
  have hN : ‖N‖ = ‖w‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable w)]
  have hmaj : ∀ z, |w z (u z)| ≤ ‖u z‖*‖w z‖ := fun z =>
    (by simpa only [Real.norm_eq_abs, mul_comm] using (w z).le_opNorm (u z))
  have i := m.integrable_mul n
  let B : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hb : AEStronglyMeasurable (fun z => w z (u z)) μ :=
    B.aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable w)
  have iw : Integrable (fun z => |w z (u z)|) μ := by
    apply i.mono' (by simpa only [Real.norm_eq_abs] using hb.norm)
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hmaj z
  refine ⟨iw, (integral_mono iw i hmaj).trans ?_⟩
  have he : (∫ z, ‖u z‖*‖w z‖ ∂μ) = ⟪M,N⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp, n.coeFn_toLp] with z hz hq
    change M z = _ at hz
    change N z = _ at hq
    rw [Real.inner_apply, hz, hq, mul_comm]
  change (∫ z, ‖u z‖*‖w z‖ ∂μ) ≤ ‖u‖*‖w‖
  rw [he, ← hM, ← hN]
  exact (le_abs_self _).trans (abs_real_inner_le_norm M N)

/-- For a regularized trajectory given by a primitive, the physical
pivot norm controls the whole time interval using only the state and
its dual derivative in Bochner (L^2). -/
theorem pivotPrimitive_norm_sq_le {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (v : ℝ → V) (iv : IntervalIntegrable v volume 0 T)
    (u : Lp V 2 (volume.restrict (Ioc 0 T)))
    (w : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (hu : u =ᵐ[volume.restrict (Ioc 0 T)] fun t => ∫ s in 0..t, v s)
    (hw : w =ᵐ[volume.restrict (Ioc 0 T)] fun t => hilbertPivotMass S (v t))
    (t : Icc (0 : ℝ) T) :
    ‖S (∫ s in 0..t.1, v s)‖^2 ≤ 2*‖u‖*‖w‖ := by
  let μ := volume.restrict (Ioc 0 T)
  let μ₀ := volume.restrict (Ioc 0 t.1)
  have hμ₀ : μ₀ ≤ μ := Measure.restrict_mono_set volume (Ioc_subset_Ioc_right t.2.2)
  have iv₀ : IntervalIntegrable v volume 0 t.1 := iv.mono_set (by
    rw [uIcc_of_le t.2.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right t.2.2)
  have hE := integral_pivotPrimitive_energy t.2.1 S v iv₀
  change ‖S (∫ s in 0..t.1, v s)‖^2 =
    ∫ s in 0..t.1, 2*⟪S (∫ r in 0..s, v r), S (v s)⟫_ℝ at hE
  rw [hE, intervalIntegral.integral_of_le t.2.1, integral_const_mul]
  have hEq : (fun s => ⟪S (∫ r in 0..s, v r), S (v s)⟫_ℝ) =ᵐ[μ₀] fun s => w s (u s) := by
    filter_upwards [ae_mono hμ₀ hu, ae_mono hμ₀ hw] with s hus hws
    rw [hus, hws, hilbertPivotMass_apply, real_inner_comm]
  rw [integral_congr_ae hEq]
  obtain ⟨hInt,hBound⟩ := integral_abs_dual_pairing_le_L2 u w
  have h0Int := hInt.mono_measure hμ₀
  let B : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hb : AEStronglyMeasurable (fun s => w s (u s)) μ :=
    B.aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable w)
  have hP : Integrable (fun s => w s (u s)) μ₀ :=
    h0Int.mono' (hb.mono_measure hμ₀)
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs])
  have hMono : (∫ s, |w s (u s)| ∂μ₀) ≤ ∫ s, |w s (u s)| ∂μ :=
    integral_mono_measure hμ₀ (ae_of_all _ fun _ => abs_nonneg _) hInt
  have hP' : (∫ s, w s (u s) ∂μ₀) ≤ ‖u‖*‖w‖ :=
    (integral_mono hP h0Int fun _ => le_abs_self _).trans (hMono.trans hBound)
  exact (mul_le_mul_of_nonneg_left hP' (by norm_num)).trans_eq (by ring)

/-- The actual pivot path of a vector primitive on the time interval. -/
noncomputable def pivotPrimitivePath {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ} (hT : 0 ≤ T)
    (S : V →L[ℝ] H) (v : ℝ → V) (iv : IntervalIntegrable v volume 0 T) :
    C(Icc (0 : ℝ) T, H) := by
  have hc : ContinuousOn (fun t => ∫ s in 0..t, v s) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact (absolutelyContinuousOnInterval_vectorPrimitive hT v iv).continuousOn
  exact ⟨fun t => S (∫ s in 0..t.1, v s),
    S.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hc)⟩

/-- Two regularized trajectories close in the Bochner state and dual
derivative norms are uniformly close in the actual pivot. -/
theorem pivotPrimitivePath_dist_le {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (v₀ v₁ : ℝ → V) (iv₀ : IntervalIntegrable v₀ volume 0 T) (iv₁ : IntervalIntegrable v₁ volume 0 T)
    (u₀ u₁ : Lp V 2 (volume.restrict (Ioc 0 T)))
    (w₀ w₁ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (hu₀ : u₀ =ᵐ[volume.restrict (Ioc 0 T)] fun t => ∫ s in 0..t, v₀ s)
    (hu₁ : u₁ =ᵐ[volume.restrict (Ioc 0 T)] fun t => ∫ s in 0..t, v₁ s)
    (hw₀ : w₀ =ᵐ[volume.restrict (Ioc 0 T)] fun t => hilbertPivotMass S (v₀ t))
    (hw₁ : w₁ =ᵐ[volume.restrict (Ioc 0 T)] fun t => hilbertPivotMass S (v₁ t)) :
    dist (pivotPrimitivePath hT S v₀ iv₀) (pivotPrimitivePath hT S v₁ iv₁) ≤
      Real.sqrt (2*‖u₀-u₁‖*‖w₀-w₁‖) := by
  let μ := volume.restrict (Ioc 0 T)
  have hu : (u₀-u₁ : Lp V 2 μ) =ᵐ[μ] fun t => ∫ s in 0..t, (v₀-v₁) s := by
    filter_upwards [Lp.coeFn_sub u₀ u₁, hu₀, hu₁, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t ht h₀ h₁ hmem
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le hmem.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right hmem.2
    have e₀ := iv₀.mono_set hsub
    have e₁ := iv₁.mono_set hsub
    rw [ht, Pi.sub_apply, h₀, h₁]
    exact (intervalIntegral.integral_sub e₀ e₁).symm
  have hw : (w₀-w₁ : Lp (V →L[ℝ] ℝ) 2 μ) =ᵐ[μ] fun t => hilbertPivotMass S ((v₀-v₁) t) := by
    filter_upwards [Lp.coeFn_sub w₀ w₁, hw₀, hw₁] with t ht h₀ h₁
    rw [ht, Pi.sub_apply, h₀, h₁, Pi.sub_apply, map_sub]
  refine (ContinuousMap.dist_le (Real.sqrt_nonneg _)).2 fun t => ?_
  change dist (S (∫ s in 0..t.1, v₀ s)) (S (∫ s in 0..t.1, v₁ s)) ≤ _
  have hs : uIcc 0 t.1 ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.2.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right t.2.2
  rw [dist_eq_norm, ← map_sub, ← intervalIntegral.integral_sub (iv₀.mono_set hs) (iv₁.mono_set hs)]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    (pivotPrimitive_norm_sq_le hT S (v₀-v₁) (iv₀.sub iv₁) (u₀-u₁) (w₀-w₁) hu hw t)

end DufetelleMath.Analysis
