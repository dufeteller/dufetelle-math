/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorHigh

/-!
# Integrating factors on a finite interval with measurable coefficients
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

abbrev Line := ℝ → ℝ
variable {a b v w : ℝ → ℝ} {k x y : ℝ}

theorem compose_ac (h : AbsolutelyContinuousOnInterval v x y) (hc : ContDiff ℝ 1 b) :
    AbsolutelyContinuousOnInterval (fun s => b (v s)) x y := by
  obtain ⟨K,hK⟩ := h.exists_bound
  obtain ⟨M,hM⟩ := hc.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-K) K) isCompact_Icc
  exact hM.comp_absolutelyContinuousOnInterval (fun s hs => abs_le.mp (hK s hs)) h

/-- Solve w' = b - a w without differentiating a. -/
theorem solve (ha : IntegrableOn a (time 1)) (hb : IntegrableOn b (time 1)) :
    ∃ w : Line, Continuous w ∧ Bdd (fun z => w z.1) ∧
      (∀ s ∈ time 1, (∀ t ∈ Icc (-1) s, b t = 0) → w s = 0) ∧
      ∀ s ∈ time 1, ∀ t ∈ time 1, w t - w s = ∫ u in s..t, b u - a u*w u := by
  have ht : (-1:ℝ) ≤ 0 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr ha
  let V (t : ℝ) := ∫ u in (-1:ℝ)..t, a u
  have hv : AbsolutelyContinuousOnInterval V (-1) 0 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hu : uIcc (-1:ℝ) 0 = time 1 := uIcc_of_le ht
  have hv' := hv.continuousOn
  rw [hu] at hv'
  let c (t : ℝ) := exp (V t)*b t
  have hj : IntervalIntegrable c volume (-1) 0 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr ?_
    exact hb.continuousOn_mul (continuous_exp.comp_continuousOn hv') isCompact_Icc
  let Y (t : ℝ) := ∫ u in (-1:ℝ)..t, c u
  have hy : AbsolutelyContinuousOnInterval Y (-1) 0 :=
    hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  let W (t : ℝ) := exp (-V t)*Y t
  have hw : AbsolutelyContinuousOnInterval W (-1) 0 :=
    (compose_ac hv (show ContDiff ℝ 1 (fun t : ℝ => exp (-t)) by fun_prop)).fun_mul hy
  have hc := hw.continuousOn
  rw [hu] at hc
  let r (t : ℝ) := max (-1) (min 0 t)
  have hr (t : ℝ) : r t ∈ time 1 :=
    ⟨le_max_left ..,max_le ht (min_le_left ..)⟩
  let w (t : ℝ) := W (r t)
  have hw' : Continuous w := hc.comp_continuous (by unfold r; fun_prop) hr
  have he (t : ℝ) (ht : t ∈ time 1) : w t = W t := by
    simp [w,r,min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨w,hw',⟨hw'.measurable.comp measurable_fst,|B|,abs_nonneg _,fun z =>
    (Real.norm_eq_abs _).symm.trans_le ((hB _ (hr z.1)).trans (le_abs_self _))⟩,?_,?_⟩
  · intro s hs hs'
    rw [he _ hs]
    unfold W Y
    rw [intervalIntegral.integral_of_le hs.1]
    have hz : (∫ x in Ioc (-1) s, c x) = 0 := by
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        simp [c,hs' _ (Ioc_subset_Icc_self hx)]
    rw [hz,mul_zero]
  intro s hs t hT
  have hs' : uIcc s t ⊆ time 1 := uIcc_subset_Icc hs hT
  have hd : (fun u => b u-a u*w u) =ᵐ[volume.restrict (uIcc s t)] deriv W := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral,ae_restrict_of_ae hj.ae_hasDerivAt_integral]
      with u hu' h₁ h₂
    have hu'' := hs' hu'
    have h₀ : u ∈ uIcc (-1:ℝ) 0 := hu.symm ▸ hu''
    have h₃ : HasDerivAt V (a u) u := h₁ h₀ _ left_mem_uIcc
    have h₄ : HasDerivAt Y (c u) u := h₂ h₀ _ left_mem_uIcc
    rw [show deriv W u = _ from (h₃.neg.exp.fun_mul h₄).deriv,he _ hu'']
    unfold W c
    simp only [Pi.neg_apply,exp_neg]
    field_simp
    ring
  rw [he t hT,he s hs,intervalIntegral.integral_congr_ae (a := s) (b := t)
    (f := fun u => b u-a u*w u) (g := deriv W)
    (((ae_restrict_iff' measurableSet_uIcc).mp hd).mono fun u hu₁ hu₂ => hu₁ (uIoc_subset_uIcc hu₂))]
  exact (hw.mono (by rwa [hu])).integral_deriv_eq_sub.symm

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
