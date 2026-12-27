/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveM1
import LSV.ScalarPrimitiveWeakInequality
import LSV.CoefficientTimeExtension

/-! Spatial weak differentiation in one dimension, then Fubini. No
joint differentiability, derivative in price of rho, or time derivative.
The measurable representative/AE logarithmic change-of-variable step must
still be established from the primitive physical hypotheses. -/
open MeasureTheory Set Filter
open scoped ContDiff
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- A pointwise physical derivative becomes the weighted logarithmic one. -/
theorem positive_log_chain (f : ℝ → ℝ) (D z : ℝ)
    (h : HasDerivAt f D (Real.exp z)) :
    HasDerivAt (fun w => f (Real.exp w)) (Real.exp z*D) z := by
  simpa only [Function.comp_def,mul_comm] using h.comp z (Real.hasDerivAt_exp z)

/-- The derivative of the regularized diffusion is the exact entropy field. -/
theorem positive_eta_chain (s : ℝ → ℝ) (D ε z : ℝ) (he : 0 < ε)
    (h : HasDerivAt s D (Real.exp z)) :
    HasDerivAt (fun w => positiveLogEta (s (Real.exp w)) ε (Real.exp w))
      (Real.exp z*D/Real.sqrt (Real.exp z+ε)-s (Real.exp z)*Real.exp z/
        (2*Real.sqrt (Real.exp z+ε)^3)) z := by
  have hu : 0 < Real.exp z+ε := by positivity
  have hs : Real.sqrt (Real.exp z+ε) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hd := (positive_log_chain s D z h).div
    (((Real.hasDerivAt_exp z).add_const ε).sqrt hu.ne') hs
  convert hd using 1
  · rfl
  · field_simp [hu.ne',hs] <;> ring

/-- Formula for every compact interval, with the actual AE derivative.
This is the analytic bridge from locally absolutely continuous sections
(obtained by local Lipschitzness) to the weak test convention of G0. -/
theorem positive_local_ac_weak (f D : ℝ → ℝ)
    (hAC : ∀ u v : ℝ, u < v → AbsolutelyContinuousOnInterval f u v)
    (hD : ∀ u v : ℝ, u < v → ∀ᵐ z ∂volume.restrict (Icc u v), HasDerivAt f (D z) z) :
    HasWeakScalarDerivative f D := by
  have hfi (u v : ℝ) (huv : u < v) : IntegrableOn f (Icc u v) volume := by
    have hc : ContinuousOn f (Icc u v) := by
      simpa only [uIcc_of_le huv.le] using (hAC u v huv).continuousOn
    exact hc.integrableOn_compact isCompact_Icc
  have hDi (u v : ℝ) (huv : u < v) : IntegrableOn D (Icc u v) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mp (hAC u v huv).intervalIntegrable_deriv).congr
      ((hD u v huv).mono (fun y hy => hy.deriv))
  have hcompact (K : Set ℝ) (hK : IsCompact K) : ∃ u v : ℝ, u < v ∧ K ⊆ Ioo u v := by
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) K)
    let r := max 0 R+1
    have hr : 0 < r := by dsimp [r]; linarith [le_max_left 0 R]
    refine ⟨-r,r,by linarith,?_⟩
    intro x hx
    have hb := hR x hx
    change ‖x‖ ≤ R at hb
    rw [Real.norm_eq_abs] at hb
    have hh := abs_le.mp hb
    dsimp [r]
    exact ⟨by linarith [le_max_right 0 R,hh.1],by linarith [le_max_right 0 R,hh.2]⟩
  refine ⟨?_,?_,?_⟩
  · apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨u,v,huv,hsub⟩ := hcompact K hK
    exact (hfi u v huv).mono_set (hsub.trans Ioo_subset_Icc_self)
  · apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨u,v,huv,hsub⟩ := hcompact K hK
    exact (hDi u v huv).mono_set (hsub.trans Ioo_subset_Icc_self)
  · intro φ
    obtain ⟨u,v,huv,hsub⟩ := hcompact (tsupport (φ : ℝ → ℝ)) φ.property.2
    have hφ : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) u v :=
      (φ.property.1.of_le (by simp : (1:ℕ∞)≤∞)).contDiffOn.absolutelyContinuousOnInterval
    have hφu : φ u=0 := Function.notMem_support.mp (fun h => (lt_irrefl u) (hsub (subset_closure h)).1)
    have hφv : φ v=0 := Function.notMem_support.mp (fun h => (lt_irrefl v) (hsub (subset_closure h)).2)
    have hi := (hAC u v huv).integral_mul_deriv_eq_deriv_mul hφ
    rw [hφu,hφv,mul_zero,mul_zero,sub_self,zero_sub,intervalIntegral.integral_of_le huv.le,
      intervalIntegral.integral_of_le huv.le,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hi
    have he : (∫ y in Icc u v,deriv f y*φ y) = ∫ y in Icc u v,D y*φ y :=
      integral_congr_ae ((hD u v huv).mono (fun y hy => by dsimp; rw [hy.deriv]))
    rw [he] at hi
    have hsφ : Function.support (φ : ℝ → ℝ) ⊆ Icc u v := (subset_closure.trans hsub).trans Ioo_subset_Icc_self
    have hsd : Function.support (deriv (φ : ℝ → ℝ)) ⊆ Icc u v := (support_deriv_subset.trans hsub).trans Ioo_subset_Icc_self
    have he0 (F G : ℝ → ℝ) (hG : Function.support G ⊆ Icc u v) :
        (∫ y in Icc u v,F y*G y) = ∫ y,F y*G y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [Function.notMem_support.mp (fun hz => hy (hG hz)),mul_zero])
    rw [he0 D φ hsφ,he0 f (deriv (φ : ℝ → ℝ)) hsd] at hi
    linarith

/-- Fubini for the other direction, needed only to prove ellX=0. -/
theorem positive_sectionwise_price_weak (f D : ℝ×ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (hD : LocallyIntegrable D volume)
    (hsec : ∀ᵐ y : ℝ ∂volume, HasWeakScalarDerivative (fun x => f (x,y)) (fun x => D (x,y))) :
    HasWeakDirectionalDerivative f D (1,0) := by
  refine ⟨hf,hD,?_⟩
  intro φ
  have hs : ContDiff ℝ ∞ (smoothTestDerivative (1,0) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk := φ.property.2.fderiv_apply ℝ (1,0)
  have hLi := local_test_integrable D hD φ
  have hRi : Integrable (fun z => f z*smoothTestDerivative (1,0) φ z) volume := by
    simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hs.continuous hk
  rw [Measure.volume_eq_prod ℝ ℝ] at hLi hRi ⊢
  rw [integral_prod_symm _ hLi,integral_prod_symm _ hRi,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hsec] with y hy
  have hh := hy.2.2 (scalarTestSection φ y)
  simp_rw [scalarTestSection_derivative] at hh
  exact hh

/-- The price-independent variance has zero weak price derivative. -/
theorem positive_log_variance_price_zero (f : ℝ → ℝ)
    (hf : LocallyIntegrable (fun z : ℝ×ℝ => f z.2) volume) :
    HasWeakDirectionalDerivative (fun z : ℝ×ℝ => f z.2) (fun _ => 0) (1,0) :=
  positive_sectionwise_price_weak _ _ hf continuous_const.locallyIntegrable
    (ae_of_all _ (fun y => constant_hasWeakScalarDerivative (f y)))

end
end LSV.PositiveFactor.Scaffold
