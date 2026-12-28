/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompactGammaMomentTests
import DufetelleMath.MathematicalFinance.CIRProductCompensation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact tests of the compensating flux and of gamma stationarity. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

/-- The compensating gamma flux integrates by parts against smooth tests supported in the positive interior. -/
theorem cirCompensatedGamma_factorWeakFlux {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hComp : HasCompactSupport ψ) (hSupp : tsupport ψ ⊆ Ioi 0) :
    (∫ y in Ioi (0 : ℝ), (y/ν)*gammaPDFReal ν rate y*deriv ψ y) =
      -(∫ y in Ioi (0 : ℝ), ((1-y/(ν/rate))*gammaPDFReal ν rate y)*ψ y) := by
  let π := gammaPDFReal ν rate
  let A (y : ℝ) := y/ν*ψ y
  let F (y : ℝ) := A y*π y
  have hy : ContDiff ℝ ∞ (fun y : ℝ => y/ν) := contDiff_id.div_const ν
  have hAS : tsupport A ⊆ Ioi 0 := tsupport_mul_subset_right.trans hSupp
  have hA : HasCompactSupport A := hComp.mul_left
  obtain ⟨hF,hFC,_⟩ := cirGamma_compactProfile_smooth ν rate A (hy.mul hψ) hA hAS
  have hF0 : F 0 = 0 := by simp only [F,A,zero_div,zero_mul]
  have hZero : (∫ y in Ioi (0 : ℝ), deriv F y) = 0 := by
    have he : (∫ y in Ioi (0 : ℝ), deriv F y) = -F 0 := hFC.integral_Ioi_deriv_eq (hF.of_le (by simp)) 0
    rw [hF0,neg_zero] at he
    exact he
  have hEq (y : ℝ) (hy0 : y ∈ Ioi (0 : ℝ)) :
      deriv F y = (y/ν)*π y*deriv ψ y+((1-y/(ν/rate))*π y)*ψ y := by
    have hπ : HasDerivAt (fun z => z/ν*π z) ((1-y/(ν/rate))*π y) y := by
      have he := (hasDerivAt_mul_cirGammaPDF hν hr hy0).div_const ν
      convert he using 1
      · funext z
        change z/ν*π z = z*π z/ν
        ring
      · change (1-y/(ν/rate))*π y = (ν*(1-y/(ν/rate))*π y)/ν
        field_simp [hν.ne']
    have he := (hπ.mul (hψ.differentiable (by simp) y).hasDerivAt).deriv
    have hFun : F = fun z => z/ν*π z*ψ z := by funext z; dsimp only [F,A]; ring
    rw [hFun]
    change deriv ((fun z => z/ν*π z)*ψ) y = _
    exact he.trans (add_comm _ _)
  have hψd := (contDiff_infty_iff_deriv.mp hψ).2
  let B (y : ℝ) := y/ν*deriv ψ y
  let C (y : ℝ) := (1-y/(ν/rate))*ψ y
  have hB : ContDiff ℝ ∞ B := hy.mul hψd
  have hC : ContDiff ℝ ∞ C := (contDiff_const.sub (contDiff_id.div_const _)).mul hψ
  have hBI : tsupport B ⊆ Ioi 0 := tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hSupp)
  have hCI : tsupport C ⊆ Ioi 0 := tsupport_mul_subset_right.trans hSupp
  have hB₀ := cirGamma_compactProfile_smooth ν rate B hB hComp.deriv.mul_left hBI
  have hC₀ := cirGamma_compactProfile_smooth ν rate C hC hComp.mul_left hCI
  have h₁ : IntegrableOn (fun y => (y/ν)*π y*deriv ψ y) (Ioi 0) := by
    refine (hB₀.1.continuous.integrable_of_hasCompactSupport hB₀.2.1).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp only [B,π]
    ring
  have h₂ : IntegrableOn (fun y => ((1-y/(ν/rate))*π y)*ψ y) (Ioi 0) := by
    refine (hC₀.1.continuous.integrable_of_hasCompactSupport hC₀.2.1).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp only [C,π]
    ring
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hEq
  rw [hZero,integral_add h₁ h₂] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- The vertical CIR generator contributes zero to compact interior tests under its stationary gamma law. -/
theorem cirCompensatedGamma_stationaryWeak {κ θ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hComp : HasCompactSupport ψ) (hSupp : tsupport ψ ⊆ Ioi 0) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    (ξ^2/2)*(∫ y in Ioi (0 : ℝ), y*gammaPDFReal ν rate y*deriv (deriv ψ) y)+
      ∫ y in Ioi (0 : ℝ), κ*(θ-y)*gammaPDFReal ν rate y*deriv ψ y = 0 := by
  intro ν rate
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hMean : ν/rate = θ := by dsimp only [ν,rate]; field_simp
  have h := cirCompensatedGamma_factorWeakFlux hν hr (contDiff_infty_iff_deriv.mp hψ).2 hComp.deriv
    (tsupport_deriv_subset.trans hSupp)
  rw [hMean] at h
  have hX (y : ℝ) : y*gammaPDFReal ν rate y*deriv (deriv ψ) y =
      ν*((y/ν)*gammaPDFReal ν rate y*deriv (deriv ψ) y) := by field_simp [hν.ne']
  have hY (y : ℝ) : κ*(θ-y)*gammaPDFReal ν rate y*deriv ψ y =
      (ξ^2/2*ν)*(((1-y/θ)*gammaPDFReal ν rate y)*deriv ψ y) := by
    dsimp only [ν]
    field_simp [hθ.ne',hξ.ne']
  simp_rw [hX,hY,integral_const_mul,h]
  ring

end DufetelleMath.MathematicalFinance
