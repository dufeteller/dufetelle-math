/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftWeakPairings
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiating divided compact tests in the weighted CIR pairing. -/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal ContDiff Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace DufetelleMath.MathematicalFinance

private theorem cirInteriorTest_backward_difference_tendsto (v : cirInteriorTests) (z : ℝ × ℝ) :
    Tendsto (fun h : ℝ => (v.val (z.1-h,z.2)-v.val z)/h) (𝓝[>] 0)
      (𝓝 (-fderiv ℝ v.val z (1,0))) := by
  let f (r : ℝ) := v.val (z.1-r,z.2)
  have hv : ContDiff ℝ ∞ v.val := v.prop.1
  have h₁ : HasDerivAt (fun r : ℝ => z.1-r) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z.1).sub (hasDerivAt_id 0)
    change HasDerivAt (fun r : ℝ => z.1-r) (0-1) 0 at h
    simpa only [zero_sub] using h
  have hA : HasDerivAt (fun r : ℝ => (z.1-r,z.2)) (-1,0) 0 := h₁.prodMk (hasDerivAt_const 0 z.2)
  have hd : HasDerivAt f (-fderiv ℝ v.val z (1,0)) 0 := by
    have hV := (hv.differentiable (by simp) z).hasFDerivAt
    have hZ : (fun r : ℝ => (z.1-r,z.2)) 0 = z := Prod.ext (sub_zero _) rfl
    have hV' : HasFDerivAt v.val (fderiv ℝ v.val z) ((fun r : ℝ => (z.1-r,z.2)) 0) := by
      rw [hZ]
      exact hV
    have h' : HasDerivAt f (fderiv ℝ v.val z (-1,0)) 0 := hV'.comp_hasDerivAt 0 hA
    rw [show ((-1,0) : ℝ × ℝ) = -((1,0) : ℝ × ℝ) from Prod.ext rfl (by simp), map_neg] at h'
    exact h'
  refine hd.tendsto_slope_zero_right.congr fun r => ?_
  rw [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm]
  simp only [f,sub_zero,Prod.eta]

/-- Backward difference quotients of compact tests converge under the
weighted pairing with any square-integrable state. Division by the physical
density gives the ordinary distributional price derivative. -/
theorem tendsto_cirCompactTest_backwardDifference_pairing {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) (v : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let d := cirEnergyDensity ν rate j heavy
    Tendsto (fun h : ℝ => ∫ z, u z*(((v.val (z.1-h,z.2)-v.val z)/h)/d z) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, u z*((-fderiv ℝ v.val z (1,0))/d z) ∂μ)) := by
  intro μ d
  let U : Set (ℝ × ℝ) := {z | 0 < z.2}
  let S := tsupport v.val
  let K : Set (ℝ × ℝ) := S+(Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ))
  have hv : ContDiff ℝ ∞ v.val := v.prop.1
  have hvC : HasCompactSupport v.val := v.prop.2.1
  have hS : S ⊆ U := v.prop.2.2
  have hSk : IsCompact S := hvC
  have hK : IsCompact K := hSk.add (isCompact_Icc.prod isCompact_singleton)
  have hKU : K ⊆ U := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    have hx₀ : 0 < x.2 := hS hx
    have hy₀ : y.2 = 0 := hy.2
    change 0 < x.2+y.2
    simpa only [hy₀,add_zero] using hx₀
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ d z := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1,zero_lt_one,by rw [h]; simp⟩
    · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn h ((cirEnergyDensity_interior hν hr j heavy).1.mono hKU)
      exact ⟨d z,(cirEnergyDensity_interior hν hr j heavy).2 z (hKU hz),fun y hy => hmin hy⟩
  obtain ⟨C,hC,hD⟩ := hvC.exists_bound_iteratedFDeriv hv 1
  let C' : ℝ≥0 := ⟨C,hC⟩
  have hLip : LipschitzWith C' v.val := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hv.differentiable (by simp))
    intro z
    exact_mod_cast (show ‖fderiv ℝ v.val z‖ ≤ C by
      simpa only [norm_iteratedFDeriv_one] using hD 1 le_rfl z)
  let bound (z : ℝ × ℝ) := K.indicator (fun z => C/δ*‖u z‖) z
  have hKfin : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact hK.measure_lt_top⟩
  have hInt : Integrable bound μ := (integrable_indicator_iff hK.measurableSet).2
    ((((Lp.memLp u).norm.mono_measure (Measure.restrict_le_self : μ.restrict K ≤ μ)).integrable
      (by norm_num)).const_mul (C/δ))
  let F (h : ℝ) (z : ℝ × ℝ) := u z*(((v.val (z.1-h,z.2)-v.val z)/h)/d z)
  have hd : Measurable d := cirEnergyDensity_measurable ν rate j heavy
  refine tendsto_integral_filter_of_dominated_convergence (F := F) bound ?_ ?_ hInt ?_
  · exact Eventually.of_forall fun h => (Lp.aestronglyMeasurable u).mul
      ((((hv.continuous.comp (by fun_prop : Continuous (fun z : ℝ × ℝ => (z.1-h,z.2)))).measurable.sub
        hv.continuous.measurable).div measurable_const).div hd).aestronglyMeasurable
  · have hn₀ : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 :=
      hn₀.and (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one))
    filter_upwards [hn] with h hh
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ K
      · have hds : 0 < d z := hδ.trans_le (hδK z hz)
        have hdist : dist (z.1-h,z.2) z = h := by
          rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hh.1,max_eq_left hh.1.le]
        have hU : ‖v.val (z.1-h,z.2)-v.val z‖ ≤ C*h := by
          have hs := hLip.dist_le_mul (z.1-h,z.2) z
          rwa [hdist,dist_eq_norm] at hs
        rw [show bound z = C/δ*‖u z‖ from indicator_of_mem hz _,show F h z = _ from rfl,
          norm_mul, norm_div,norm_div,Real.norm_of_nonneg hds.le,Real.norm_of_nonneg hh.1.le]
        have hQ : ‖v.val (z.1-h,z.2)-v.val z‖/h ≤ C := (div_le_iff₀ hh.1).2 hU
        have hM := (div_le_div_of_nonneg_right hQ hds.le).trans
          (div_le_div_of_nonneg_left hC hδ (hδK z hz))
        exact (mul_le_mul_of_nonneg_left hM (norm_nonneg _)).trans_eq (mul_comm _ _)
      · have h₀ : v.val z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hz₀
          exact hz ⟨z,hz₀,(0,0),⟨by norm_num,by simp⟩,add_zero _⟩
        have h₁ : v.val (z.1-h,z.2) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hz₁
          exact hz ⟨(z.1-h,z.2),hz₁,(h,0),⟨⟨by linarith,hh.2.le⟩,by simp⟩,
            Prod.ext (sub_add_cancel _ _) (add_zero _)⟩
        simp [F,bound,indicator_of_notMem hz,h₀,h₁]
  · exact ae_of_all _ fun z => ((cirInteriorTest_backward_difference_tendsto v z).div_const (d z)).const_mul (u z)

end DufetelleMath.MathematicalFinance
