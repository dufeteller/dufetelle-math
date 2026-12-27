/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.LocalWeightedL2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compact tests and translation increments in a weighted scalar price pivot. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Pointwise RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)

include hw hp

private theorem testDivWeight_memLp {φ : ℝ → ℝ} (hφ : Continuous φ) (hC : HasCompactSupport φ) :
    MemLp (fun x => φ x/w x) 2 μ := by
  let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hw
  have hc := hφ.div hw (fun x => (hp x).ne')
  have hs : HasCompactSupport (fun x => φ x/w x) := by
    apply hC.mono'
    intro x hx
    apply subset_tsupport
    exact fun h => hx (by simp [show φ x = 0 from h])
  exact hc.memLp_of_hasCompactSupport hs

private theorem integral_div_weight (g φ : ℝ → ℝ) :
    (∫ x, g x*(φ x/w x) ∂μ) = ∫ x, g x*φ x := by
  change (∫ x, g x*(φ x/w x) ∂volume.withDensity (fun x => ENNReal.ofReal (w x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ENNReal.ofReal (w x)).toReal • (g x*(φ x/w x)) = g x*φ x
    rw [ENNReal.toReal_ofReal (hp x).le,smul_eq_mul]
    field_simp [(hp x).ne']

/-- Divide a compact test by the positive weight to obtain the ordinary
distributional pairing as a continuous functional on the weighted pivot. -/
theorem exists_weightedPriceTestPairing {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hC : HasCompactSupport φ) :
    ∃ L : Lp ℝ 2 μ →L[ℝ] ℝ, ∀ u, L u = ∫ x, u x*φ x := by
  let h := testDivWeight_memLp hw hp hφ hC
  let v := h.toLp (fun x => φ x/w x)
  let L := innerSL ℝ v
  refine ⟨L, fun u => ?_⟩
  rw [← integral_div_weight hw hp]
  change ⟪v,u⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,mul_comm]

/-- The weighted pairings against backward differences of a compact
smooth test converge to the pairing against its negative derivative. -/
theorem tendsto_weightedPriceTest_backwardDifference (u : Lp ℝ 2 μ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => ∫ x, u x*((φ (x-h)-φ x)/h))
      (𝓝[>] 0) (𝓝 (∫ x, u x*(-deriv φ x))) := by
  simp_rw [← integral_div_weight hw hp]
  let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hw
  let K := tsupport φ + Icc (-1 : ℝ) 1
  have hK : IsCompact K := (show IsCompact (tsupport φ) from hC).add isCompact_Icc
  obtain ⟨δ,hδ,hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ w x := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1,zero_lt_one,by rw [h]; simp⟩
    · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn h hw.continuousOn
      exact ⟨w x,hp x,fun y hy => hm hy⟩
  obtain ⟨C,hC₀,hD⟩ := hC.exists_bound_iteratedFDeriv hφ 1
  let c : ℝ≥0 := ⟨C,hC₀⟩
  have hL : LipschitzWith c φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by simp))
    intro x
    exact_mod_cast (show ‖fderiv ℝ φ x‖ ≤ C by
      simpa only [norm_iteratedFDeriv_one] using hD 1 le_rfl x)
  let B := K.indicator (fun x => C/δ*‖u x‖)
  let _ : IsFiniteMeasure ((μ).restrict K) := ⟨by
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hK.measure_lt_top⟩
  have hB : Integrable B μ := (integrable_indicator_iff hK.measurableSet).2
    ((((Lp.memLp u).norm.mono_measure (Measure.restrict_le_self : (μ).restrict K ≤ μ)).integrable
      (by norm_num)).const_mul (C/δ))
  let F (h x : ℝ) := u x*(((φ (x-h)-φ x)/h)/w x)
  refine tendsto_integral_filter_of_dominated_convergence (F := F) B ?_ ?_ hB ?_
  · exact Eventually.of_forall fun h => (Lp.aestronglyMeasurable u).mul
      (((((hφ.continuous.comp (by fun_prop : Continuous (fun x : ℝ => x-h))).measurable.sub
        hφ.continuous.measurable).div measurable_const).div hw.measurable).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with h h₀ h₁
    have hh : 0 < h := h₀
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · have hv : 0 < w x := hp x
        have hdist : dist (x-h) x = h := by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hh]
        have hU : ‖φ (x-h)-φ x‖ ≤ C*h := by
          have hs := hL.dist_le_mul (x-h) x
          rwa [hdist,dist_eq_norm] at hs
        rw [show B x = C/δ*‖u x‖ from indicator_of_mem hx _,show F h x = _ from rfl,
          norm_mul,norm_div,norm_div,Real.norm_of_nonneg hv.le,Real.norm_of_nonneg hh.le]
        have hQ : ‖φ (x-h)-φ x‖/h ≤ C := (div_le_iff₀ hh).2 hU
        have hM := (div_le_div_of_nonneg_right hQ hv.le).trans
          (div_le_div_of_nonneg_left hC₀ hδ (hδK x hx))
        exact (mul_le_mul_of_nonneg_left hM (norm_nonneg _)).trans_eq (mul_comm _ _)
      · have hφ₀ : φ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx₀
          exact hx ⟨x,hx₀,0,by norm_num,add_zero _⟩
        have hφ₁ : φ (x-h) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx₁
          exact hx ⟨x-h,hx₁,h,⟨by linarith,(show h < 1 from h₁).le⟩,sub_add_cancel _ _⟩
        simp [F,B,indicator_of_notMem hx,hφ₀,hφ₁]
  · exact ae_of_all _ fun x => by
      have h := (hφ.differentiable (by simp) x).hasDerivAt
      have h₁ : HasDerivAt (fun r : ℝ => x-r) (-1) 0 := by
        have hsub := (hasDerivAt_const (0 : ℝ) x).sub (hasDerivAt_id 0)
        change HasDerivAt (fun r : ℝ => x-r) (0-1) 0 at hsub
        simpa only [zero_sub] using hsub
      have hd : HasDerivAt (fun r : ℝ => φ (x-r)) (-deriv φ x) 0 := by
        have h' : HasDerivAt φ (deriv φ x) ((fun r : ℝ => x-r) 0) := by simpa only [sub_zero] using h
        simpa only [Function.comp_def,mul_neg,mul_one] using h'.comp 0 h₁
      have hs : Tendsto (fun h : ℝ => (φ (x-h)-φ x)/h) (𝓝[>] 0) (𝓝 (-deriv φ x)) := by
        refine hd.tendsto_slope_zero_right.congr fun r => ?_
        simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
      exact (hs.div_const (w x)).const_mul (u x)


/-- If the observed scalar field translates by ordinary price shifts,
the distributional pairings of its forward difference converge. -/
theorem tendsto_weightedPricePairing_forwardDifference (p : ℝ → Lp ℝ 2 μ) (u : Lp ℝ 2 μ)
    (hs : ∀ h : ℝ, p h =ᵐ[μ] fun x => u (x+h)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (L : Lp ℝ 2 μ →L[ℝ] ℝ) (hL : ∀ v, L v = ∫ x, v x*φ x) :
    Tendsto (fun h : ℝ => L (h⁻¹ • (p h-u))) (𝓝[>] 0)
      (𝓝 (∫ x, u x*(-deriv φ x))) := by
  refine (tendsto_weightedPriceTest_backwardDifference hw hp u hφ hC).congr fun h => ?_
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hS : ∀ᵐ x ∂volume, p h x = u (x+h) := hAC.ae_le (hs h)
  have hShift : (∫ x, p h x*φ x) = ∫ x, u x*φ (x-h) := by
    calc
      _ = ∫ x, u (x+h)*φ x :=
        integral_congr_ae (hS.mono fun x hx => congrArg (·*φ x) hx)
      _ = _ := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (fun x : ℝ => u x*φ (x-h)) h)
  let ψ := fun x : ℝ => φ (x-h)
  have hc : Continuous ψ := hφ.continuous.comp (by fun_prop)
  have hψ : HasCompactSupport ψ := hC.comp_homeomorph (Homeomorph.addRight (-h))
  have hi₀ : Integrable (fun x => u x*(φ x/w x)) μ :=
    (Lp.memLp u).integrable_mul (testDivWeight_memLp hw hp hφ.continuous hC)
  have hi₁ : Integrable (fun x => u x*(ψ x/w x)) μ :=
    (Lp.memLp u).integrable_mul (testDivWeight_memLp hw hp hc hψ)
  calc
    _ = ∫ x, h⁻¹*(u x*(ψ x/w x)-u x*(φ x/w x)) ∂μ := by
      rw [← integral_div_weight hw hp]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only [ψ]; ring
    _ = _ := by
      rw [integral_const_mul,integral_sub hi₁ hi₀,integral_div_weight hw hp,integral_div_weight hw hp,
        L.map_smul,L.map_sub,smul_eq_mul,hL,hL,hShift]

end DufetelleMath.Analysis
