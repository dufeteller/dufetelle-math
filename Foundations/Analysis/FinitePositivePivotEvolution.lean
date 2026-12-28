/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearVolterraInitialValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Foundations.Analysis.MovingMassGalerkin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space

/-! Finite Galerkin evolution and the energy estimate for a positive fixed pivot. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Matrix RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.Analysis

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A positive definite pivot form on the finite Galerkin space
identifies that space continuously with its dual. -/
noncomputable def finitePivotMassEquiv (J : E →L[ℝ] E →L[ℝ] ℝ)
    (hJ : ∀ u, u ≠ 0 → 0 < J u u) :
    E ≃L[ℝ] (E →L[ℝ] ℝ) := by
  let R : E ≃L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let M := R.symm.toContinuousLinearMap.comp J
  have hI : Function.Injective J := by
    intro x y hxy
    have hz : J (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : J (x-y) (x-y) = 0 := DFunLike.congr_fun hz _
    exact sub_eq_zero.mp (by_contra fun h => (hJ (x-y) h).ne' h0)
  have hM : Function.Injective M := R.symm.injective.comp hI
  have hS : Function.Surjective M :=
    (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp hM
  have hS' : Function.Surjective J := by
    intro z
    obtain ⟨x, hx⟩ := hS (R.symm z)
    exact ⟨x, R.symm.injective hx⟩
  exact ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.2 hI) (LinearMap.range_eq_top.2 hS')

@[simp]
theorem finitePivotMassEquiv_apply (J : E →L[ℝ] E →L[ℝ] ℝ)
    (hJ : ∀ u, u ≠ 0 → 0 < J u u) (u : E) :
    finitePivotMassEquiv J hJ u = J u := rfl

/-- A continuous family of finite forms and an integrable dual source
give a finite Galerkin trajectory with mass equation and initial value. -/
theorem exists_finitePivotEvolution {T : ℝ} (hT : 0 ≤ T)
    (J : E →L[ℝ] E →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E →L[ℝ] ℝ))
    (F : ℝ → E →L[ℝ] ℝ) (hF : IntervalIntegrable F volume 0 T) (u₀ : E) :
    ∃ u : C(Icc (0 : ℝ) T, E),
      u ⟨0, le_rfl, hT⟩ = u₀ ∧
      (∀ t : Icc (0 : ℝ) T, J (u t) =
        J u₀ + ∫ s in 0..t.1, F s - A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) ∧
      ∀ᵐ t, t ∈ Ioo (0 : ℝ) T → ∃ du : E,
        HasDerivAt (fun s => u (projIcc 0 T hT s)) du t ∧
        J du = F t - A (projIcc 0 T hT t) (u (projIcc 0 T hT t)) := by
  let R := finitePivotMassEquiv J hJ
  let I := R.symm.toContinuousLinearMap
  let B : C(Icc (0 : ℝ) T, E →L[ℝ] E) :=
    ⟨fun t => -(I.comp (A t)), ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E I).continuous.comp
      A.continuous).neg⟩
  let b (s : ℝ) := I (F s)
  have hb : IntervalIntegrable b volume 0 T := ⟨I.integrable_comp hF.1, I.integrable_comp hF.2⟩
  obtain ⟨u, ⟨hEq, h0, hd⟩, -⟩ := exists_unique_linear_ae_differential_curve hT B b hb u₀
  refine ⟨u, h0, fun t => ?_, ?_⟩
  · have h := congrArg J (hEq t)
    have hI : IntervalIntegrable (fun s => F s - A (projIcc 0 T hT s) (u (projIcc 0 T hT s)))
        volume 0 t.1 := by
      have hAc : Continuous (fun s => A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) :=
        (A.continuous.comp (continuous_projIcc)).clm_apply
          (u.continuous.comp (continuous_projIcc))
      exact (hF.mono_set (by simpa [uIcc_of_le t.prop.1, uIcc_of_le hT] using
        (Icc_subset_Icc_right t.prop.2))).sub (hAc.intervalIntegrable _ _)
    have he (s : ℝ) : B (projIcc 0 T hT s) (u (projIcc 0 T hT s)) + b s =
        I (F s - A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) := by
      change -I (A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) + I (F s) = _
      rw [map_sub, sub_eq_neg_add]
    simp_rw [he] at h
    rw [map_add, I.intervalIntegral_comp_comm hI] at h
    simpa only [show ∀ x, J (I x) = x from fun x => R.apply_symm_apply x] using h
  · filter_upwards [hd] with t ht hti
    refine ⟨_, ht hti, ?_⟩
    change J (-I (A (projIcc 0 T hT t) (u (projIcc 0 T hT t))) + I (F t)) = _
    simp only [map_add, map_neg, show ∀ x, J (I x) = x from fun x => R.apply_symm_apply x]
    abel

end

section

/-- The scalar energy of a finite-dimensional primitive curve is
absolutely continuous for every fixed bounded bilinear form. -/
theorem absolutelyContinuousOnInterval_finitePivot_energy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (J : E →L[ℝ] E →L[ℝ] ℝ) (u w : ℝ → E) (u₀ : E)
    (hw : IntervalIntegrable w volume 0 T)
    (h : ∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in 0..t, w s) :
    AbsolutelyContinuousOnInterval (fun t => J (u t) (u t)) 0 T := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b := Module.Free.chooseBasis ℝ E
  let r : E →L[ℝ] (ι → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  let z (t : ℝ) := r (u t)
  let rate (t : ℝ) := r (w t)
  let M (_ : ℝ) : Matrix ι ι ℝ := fun i j => J (b i) (b j)
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : z t = r u₀ + ∫ s in 0..t, rate s := by
    have hI : IntervalIntegrable w volume 0 t := hw.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2)
    rw [show z t = r (u t) from rfl, h t ht, map_add, ← r.intervalIntegral_comp_comm hI]
  have hr : IntervalIntegrable rate volume 0 T := ⟨r.integrable_comp hw.1, r.integrable_comp hw.2⟩
  have hM (i j : ι) : ContDiffOn ℝ 1 (fun t => M t i j) (Icc 0 T) := contDiffOn_const
  have he := (absolutelyContinuousOnInterval_moving_galerkin_integral hT M z rate (r u₀) hr hz hM).2
  refine he.congr (fun t _ => ?_)
  have hExpand : u t = ∑ i, z t i • b i := (b.sum_equivFun (u t)).symm
  calc
    z t ⬝ᵥ (M t *ᵥ z t) = ∑ i, ∑ j, (z t i * z t j) * J (b i) (b j) := by
      unfold Matrix.mulVec dotProduct
      simp only [M, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = J (∑ i, z t i • b i) (∑ i, z t i • b i) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        Finset.mul_sum, smul_eq_mul, mul_assoc]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = J (u t) (u t) := by rw [← hExpand]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The finite Galerkin state has a uniform square-integral bound under a
Gårding estimate for the full form. This bound is independent of the
inverse of the finite mass matrix. -/
theorem exists_finitePivotEvolution_energy_bound {T : ℝ} (hT : 0 ≤ T)
    (J : E →L[ℝ] E →L[ℝ] ℝ) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E →L[ℝ] ℝ))
    (F : ℝ → E →L[ℝ] ℝ)
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u) :
    ∃ u : C(Icc (0 : ℝ) T, E), u ⟨0, le_rfl, hT⟩ = 0 ∧
      (∀ t : Icc (0 : ℝ) T, J (u t) =
        ∫ s in 0..t.1, F s - A (projIcc 0 T hT s) (u (projIcc 0 T hT s))) ∧
      (∫ t in Ioc 0 T, ‖u (projIcc 0 T hT t)‖^2) ≤
        (Real.exp (k*T)/κ^2)*(∫ t in Ioc 0 T, ‖F t‖^2) := by
  let μ := volume.restrict (Ioc 0 T)
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hFI : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hF.integrable (by norm_num))
  obtain ⟨u, h0, hEq, hDeriv⟩ := exists_finitePivotEvolution hT J hJ A F hFI 0
  let U (t : ℝ) := u (projIcc 0 T hT t)
  let R := finitePivotMassEquiv J hJ
  let I := R.symm.toContinuousLinearMap
  let W (t : ℝ) := F t - A (projIcc 0 T hT t) (U t)
  let 𝓔 (t : ℝ) := J (U t) (U t)/2
  let 𝓓 (t : ℝ) := κ/2*‖U t‖^2
  let 𝓕 (t : ℝ) := ‖F t‖^2/(2*κ)
  have hC : Continuous U := u.continuous.comp continuous_projIcc
  have hW : IntervalIntegrable W volume 0 T :=
    hFI.sub (((A.continuous.comp continuous_projIcc).clm_apply hC).intervalIntegrable _ _)
  have hWI : IntervalIntegrable (fun t => I (W t)) volume 0 T :=
    ⟨I.integrable_comp hW.1, I.integrable_comp hW.2⟩
  have hMass (t : ℝ) (ht : t ∈ Icc 0 T) : J (U t) = ∫ s in 0..t, W s := by
    simpa only [projIcc_of_mem hT ht, map_zero, zero_add, W, U] using hEq ⟨t, ht⟩
  have hPrim (t : ℝ) (ht : t ∈ Icc 0 T) : U t = 0 + ∫ s in 0..t, I (W s) := by
    have hsub : IntervalIntegrable W volume 0 t :=
      hW.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    rw [zero_add, I.intervalIntegral_comp_comm hsub, ← hMass t ht]
    exact (R.symm_apply_apply (U t)).symm
  have hEAC : AbsolutelyContinuousOnInterval 𝓔 0 T := by
    have h := absolutelyContinuousOnInterval_finitePivot_energy hT J U (fun t => I (W t)) 0 hWI hPrim
    have hConst : ContDiffOn ℝ 1 (fun _ : ℝ => (2 : ℝ)⁻¹) (uIcc 0 T) := contDiffOn_const
    simpa only [𝓔, div_eq_mul_inv, Pi.mul_def] using h.mul hConst.absolutelyContinuousOnInterval
  have hDInt : IntervalIntegrable 𝓓 volume 0 T :=
    (continuous_const.mul (hC.norm.pow 2)).intervalIntegrable _ _
  have hFInt : IntervalIntegrable 𝓕 volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    exact ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).div_const _
  have iD (t : ℝ) : 0 ≤ 𝓓 t := by dsimp [𝓓]; positivity
  have iF (t : ℝ) : 0 ≤ 𝓕 t := by dsimp [𝓕]; positivity
  have e0 : 𝓔 0 = 0 := by
    dsimp [𝓔, U]
    simp [h0]
  have hEn (t : ℝ) : 0 ≤ 𝓔 t := by
    by_cases hU : U t = 0
    · simp [𝓔, hU]
    · exact div_nonneg (hJ (U t) hU).le (by norm_num)
  have hIneq : ∀ᵐ t, t ∈ Ioo 0 T →
      ∃ d, HasDerivAt 𝓔 d t ∧ d+𝓓 t ≤ k*𝓔 t+𝓕 t := by
    filter_upwards [hDeriv] with t ht ht'
    obtain ⟨du, hdu, he⟩ := ht ht'
    have hdu' : HasDerivAt U du t := hdu
    have hE : HasDerivAt 𝓔 (J du (U t)) t := by
      have h := ((J.hasFDerivAt.comp_hasDerivAt t hdu').clm_apply hdu').div_const 2
      change HasDerivAt 𝓔 (((J du) (U t)+(J (U t)) du)/2) t at h
      rw [hSymm (U t) du] at h
      convert h using 1
      ring
    have hTest : J du (U t) = F t (U t) - A (projIcc 0 T hT t) (U t) (U t) :=
      DFunLike.congr_fun he _
    have hLocal := hG (projIcc 0 T hT t) (U t)
    have hPair : F t (U t) ≤ κ/2*‖U t‖^2+𝓕 t := by
      refine (le_abs_self _).trans (((F t).le_opNorm (U t)).trans ?_)
      have h0 := sq_nonneg (κ*‖U t‖-‖F t‖)
      have hCalc : (κ/2*‖U t‖^2+𝓕 t)*(2*κ) = κ^2*‖U t‖^2+‖F t‖^2 := by
        dsimp [𝓕]
        field_simp [hκ.ne']
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*κ)
      rw [hCalc]
      nlinarith only [h0]
    refine ⟨_, hE, ?_⟩
    rw [hTest]
    dsimp [𝓓, 𝓔] at *
    linarith only [hPair, hLocal]
  have hBudget := dissipative_energy_le_of_ae_hasDerivAt hT hk 𝓔 𝓓 𝓕 hEAC hDInt hFInt
    (ae_of_all _ fun t _ => iD t) (ae_of_all _ fun t _ => iF t) hIneq T ⟨hT, le_rfl⟩
  rw [e0, zero_add, sub_zero] at hBudget
  have hDrop := (le_add_of_nonneg_left (hEn T)).trans hBudget
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT] at hDrop
  change (∫ z, κ/2*‖U z‖^2 ∂μ) ≤ Real.exp (k*T)*(∫ z, ‖F z‖^2/(2*κ) ∂μ) at hDrop
  simp_rw [div_eq_mul_inv, integral_const_mul, integral_mul_const] at hDrop
  refine ⟨u, h0, fun t => by simpa only [map_zero, zero_add] using hEq t, ?_⟩
  change (∫ z, ‖U z‖^2 ∂μ) ≤ (Real.exp (k*T)/κ^2)*(∫ z, ‖F z‖^2 ∂μ)
  apply le_of_mul_le_mul_left _ (show 0 < κ/2 by positivity)
  refine hDrop.trans_eq ?_
  field_simp [hκ.ne']

end

end DufetelleMath.Analysis
