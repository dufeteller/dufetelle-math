/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FinitePositivePivotEvolution
import Foundations.Analysis.ZeroTraceGalerkinLimit

/-! Galerkin existence in the zero-trace graph for continuous forms on a fixed pivot. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

namespace DufetelleMath.Analysis

section Restriction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restrict both arguments of a bounded bilinear form along a continuous
linear map. The restriction is itself continuous in the form norm. -/
noncomputable def restrictBilinearForm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : E →L[ℝ] V) :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := by
  let U := E →L[ℝ] ℝ
  let _ : NormedAddCommGroup U := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
  let _ : NormedSpace ℝ U := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
  let _ : NormedAddCommGroup (E →L[ℝ] U) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E U
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
  let _ : NormedAddCommGroup (V →L[ℝ] U) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V U
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedSpace ℝ (V →L[ℝ] U) := inferInstance
  let r : (V →L[ℝ] ℝ) →L[ℝ] U := (ContinuousLinearMap.compL ℝ E V ℝ).flip i
  let B : (V →L[ℝ] U) →L[ℝ] (E →L[ℝ] V) →L[ℝ] E →L[ℝ] U :=
    ContinuousLinearMap.compL ℝ E V U
  let B' : (V →L[ℝ] U) →L[ℝ] E →L[ℝ] U :=
    (ContinuousLinearMap.flip (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := V →L[ℝ] U) (F := E →L[ℝ] V)
      (G := E →L[ℝ] U) B) i
  exact B'.comp (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) U r)

@[simp]
theorem restrictBilinearForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : E →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) (u v : E) :
    restrictBilinearForm i A u v = A (i u) (i v) := rfl

end Restriction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- A finite-dimensional Galerkin solution stays uniformly bounded in
the same time-space norm as the full trial space. -/
private theorem exists_finiteGalerkinState {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] V →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u) (A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ))
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T))) {κ k : ℝ}
    (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u)
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    ∃ u : C(Icc (0 : ℝ) T, S),
      (∀ (t : Icc (0 : ℝ) T) (v : S),
        J (u t) v = ∫ s in 0..t.1, (F s - A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) v) ∧
      (∫ t in Ioc 0 T, ‖u (projIcc 0 T hT t)‖^2) ≤
        (Real.exp (k*T)/κ^2)*(∫ t in Ioc 0 T, ‖F t‖^2) := by
  let μ := volume.restrict (Ioc 0 T)
  let i := S.subtypeL
  let _ : NormedAddCommGroup (S →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (↥S) ℝ
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedSpace ℝ (S →L[ℝ] ℝ) := inferInstance
  let r : (V →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ S V ℝ).flip i
  let R := restrictBilinearForm i
  let Aₛ : C(Icc (0 : ℝ) T, S →L[ℝ] S →L[ℝ] ℝ) :=
    ⟨fun t => R (A t), R.continuous.comp A.continuous⟩
  have hr (f : V →L[ℝ] ℝ) : ‖r f‖ ≤ ‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact f.le_opNorm (x : V)
  have hFₛ : MemLp (fun t => r (F t)) 2 μ :=
    ContinuousLinearMap.comp_memLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := S →L[ℝ] ℝ) r F
  have hJₛ (u : S) (hu : u ≠ 0) : 0 < R J u u :=
    hJ (u : V) (fun e => hu (Subtype.ext e))
  have hSymmₛ (u v : S) : R J u v = R J v u := hSymm u v
  have hGₛ (t : Icc (0 : ℝ) T) (u : S) : κ*‖u‖^2 ≤ Aₛ t u u+k/2*R J u u := hG t u
  obtain ⟨u, _, hEq, hBound⟩ :=
    exists_finitePivotEvolution_energy_bound hT (R J) hJₛ hSymmₛ Aₛ
      (fun t => r (F t)) hFₛ hκ hk hGₛ
  refine ⟨u, ?_, hBound.trans ?_⟩
  · intro t v
    let e : (S →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hSrc : IntervalIntegrable (fun s => r (F s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hFₛ.integrable (by norm_num))
    have hInt : IntervalIntegrable
        (fun s => r (F s) - Aₛ (projIcc 0 T hT s) (u (projIcc 0 T hT s))) volume 0 t.1 := by
      apply (hSrc.sub (((Aₛ.continuous.comp continuous_projIcc).clm_apply
        (u.continuous.comp continuous_projIcc)).intervalIntegrable _ _)).mono_set
      rw [uIcc_of_le t.2.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right t.2.2
    exact (congrArg e (hEq t)).trans (e.intervalIntegral_comp_comm hInt).symm
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono
    · exact (memLp_two_iff_integrable_sq_norm hFₛ.aestronglyMeasurable).mp hFₛ
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    · intro t
      exact pow_le_pow_left₀ (norm_nonneg _) (hr (F t)) 2

/-- Continuous forms with a uniform Gårding bound on a fixed positive
pivot are onto the square-integrable dual space by approximation on any
increasing dense sequence of finite-dimensional test spaces. -/
theorem zeroTraceEvolutionOperator_surjective_of_galerkin_garding [SeparableSpace V]
    {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] V →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u) (A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u) :
    ∀ (S : ℕ → Submodule ℝ V), Monotone S → Dense (⋃ n, (S n : Set V)) →
    (∀ n, FiniteDimensional ℝ (S n)) → Function.Surjective (zeroTraceEvolutionOperator J (fun t => A (projIcc 0 T hT t))
      hA C hC) := by
  intro S hS hDense hFinite F
  let μ := volume.restrict (Ioc 0 T)
  let a (t : ℝ) := A (projIcc 0 T hT t)
  have ma : AEStronglyMeasurable a μ := hA
  have hApprox (n : ℕ) := by
    letI := hFinite n
    exact exists_finiteGalerkinState hT J hJ hSymm A F hκ hk hG (S n)
  choose u hEq hBound using hApprox
  let u₀ (n : ℕ) (t : ℝ) : V := (u n (projIcc 0 T hT t) : S n)
  have huC (n : ℕ) : Continuous (u₀ n) :=
    continuous_subtype_val.comp ((u n).continuous.comp continuous_projIcc)
  have hu (n : ℕ) : MemLp (u₀ n) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (huC n).aestronglyMeasurable).2
    exact ((huC n).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let U (n : ℕ) : Lp V 2 μ := (hu n).toLp (u₀ n)
  let B := lpOperatorFamily (p := 2) a ma C hC
  let M := (Real.exp (k*T)/κ^2)*(∫ t, ‖F t‖^2 ∂μ)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  refine exists_zeroTraceEvolution_preimage_of_galerkin J a ma C hC F S hS hDense U
    (M := Real.sqrt M) ?_ ?_
  · intro n
    have hNorm : ‖U n‖^2 = ∫ t, ‖u₀ n t‖^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hu n).coeFn_toLp] with t ht
      rw [real_inner_self_eq_norm_sq, ht]
    nlinarith only [hNorm, hBound n, Real.sq_sqrt hM, Real.sqrt_nonneg M,
      norm_nonneg (U n), show (∫ t, ‖u₀ n t‖^2 ∂μ) ≤ M from hBound n]
  · dsimp only
    intro n v hv
    let e : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    let W := F-B (U n)
    let P := timePrimitiveLp 0 W
    have hW : W =ᵐ[μ] fun t => F t-a t (u₀ n t) := by
      filter_upwards [Lp.coeFn_sub F (B (U n)), lpOperatorFamily_coe a ma C hC (U n),
        (hu n).coeFn_toLp] with t hsub ha hut
      change B (U n) t = a t (U n t) at ha
      rw [hsub, Pi.sub_apply, ha, hut]
    have iw : Integrable W μ := (Lp.memLp W).integrable (by norm_num)
    apply Lp.ext
    filter_upwards [e.coeFn_compLpL ((J.compLpL 2 μ) (U n)-P),
      Lp.coeFn_sub ((J.compLpL 2 μ) (U n)) P, J.coeFn_compLpL (U n),
      timePrimitiveLp_coe 0 W, (hu n).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc]
      with t ht hSub hJt hP huₜ hz htI
    rw [ht, hSub, Pi.sub_apply, hJt, huₜ, hz, Pi.zero_apply, map_sub, sub_eq_zero, hP]
    change J (u₀ n t) v = e (∫ s in 0..t, W s ∂μ)
    rw [← e.intervalIntegral_comp_comm iw.intervalIntegrable]
    have htI' : t ∈ Icc 0 T := Ioc_subset_Icc_self htI
    have h := hEq n ⟨t, htI'⟩ ⟨v, hv⟩
    rw [intervalIntegral.integral_of_le htI'.1] at h ⊢
    rw [show μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) from
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right htI'.2)]
    change J (u (n) ⟨t, htI'⟩) v = _ at h
    rw [show u₀ n t = (u n ⟨t, htI'⟩ : S n) by simp [u₀, projIcc_of_mem hT htI'], h]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right htI'.2)) hW]
      with s hs
    rw [hs]
    rfl

/-- Continuous forms with a uniform Gårding bound on a fixed positive
pivot are onto the square-integrable dual source space. -/
theorem zeroTraceEvolutionOperator_surjective_of_continuous_garding [SeparableSpace V]
    {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] V →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u) (A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u) :
    Function.Surjective (zeroTraceEvolutionOperator J (fun t => A (projIcc 0 T hT t))
      hA C hC) := by
  obtain ⟨w, hw⟩ := exists_dense_seq V
  let S (n : ℕ) : Submodule ℝ V := Submodule.span ℝ ((fun i : Fin n => w i) '' univ)
  have hS : Monotone S := by
    intro n m hnm
    apply Submodule.span_mono
    rintro _ ⟨i, -, rfl⟩
    exact ⟨Fin.castLE hnm i, mem_univ _, rfl⟩
  have hDense : Dense (⋃ n, (S n : Set V)) := by
    refine hw.mono ?_
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n+1, Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, mem_univ _, rfl⟩⟩
  have hFinite (n : ℕ) : FiniteDimensional ℝ (S n) :=
    FiniteDimensional.span_of_finite ℝ ((toFinite (univ : Set (Fin n))).image _)
  exact zeroTraceEvolutionOperator_surjective_of_galerkin_garding hT J hJ hSymm A hA C hC
    hκ hk hG S hS hDense hFinite

/-- The continuous evolution operator has a bounded inverse, with the same
source-to-graph estimate as every solution. -/
theorem exists_zeroTraceEvolutionEquiv_of_continuous_garding [SeparableSpace V]
    {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] V →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u) (A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ E : zeroTraceTimeGraph (μ := μ) J 0 ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ,
      E.toContinuousLinearMap =
        zeroTraceEvolutionOperator J (fun t => A (projIcc 0 T hT t)) hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) * ‖F‖ := by
  intro μ
  let O := zeroTraceEvolutionOperator J (fun t => A (projIcc 0 T hT t)) hA C hC
  let : CompleteSpace (zeroTraceTimeGraph (μ := μ) J 0) := completeSpace_zeroTraceTimeGraph J 0
  have hPos (u : V) : 0 ≤ J u u := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hJ u hu).le
  have hG' : ∀ᵐ t ∂μ, ∀ u, κ*‖u‖^2 ≤ A (projIcc 0 T hT t) u u+k/2*J u u :=
    ae_of_all _ fun t => hG (projIcc 0 T hT t)
  have hinj : Function.Injective O := (zeroTraceEvolutionOperator_injective_isClosed_range
    J hSymm hPos (fun t => A (projIcc 0 T hT t)) hA C hC hκ hk hG').1
  have hsurj : Function.Surjective O :=
    zeroTraceEvolutionOperator_surjective_of_continuous_garding hT J hJ hSymm A hA C hC hκ hk hG
  let E := ContinuousLinearEquiv.ofBijective O
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨E, rfl, fun F => ?_⟩
  have h := norm_zeroTraceEvolutionOperator_graph_le J hSymm hPos
    (fun t => A (projIcc 0 T hT t)) hA C hC hκ hk hG' (E.symm F)
  change ‖E.symm F‖ ≤ _ * ‖E (E.symm F)‖ at h
  rwa [E.apply_symm_apply] at h

end DufetelleMath.Analysis
