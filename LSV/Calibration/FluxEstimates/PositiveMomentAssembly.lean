/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.StabilityAssembly

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Holder with weight |p1-p2|, derived from the higher primitive moment;
-- no extra weighted first moment. Works also when epsilon = 0.
theorem weighted_difference_from_rmoment (v p q : Ω→ℝ) (r : ℝ) (hr : 1<r)
    (hv : Measurable v) (hp : Integrable p μ) (hq : Integrable q μ)
    (hv0 : ∀ x,0<v x) (hp0 : ∀ᵐ x ∂μ,0≤p x) (hq0 : ∀ᵐ x ∂μ,0≤q x)
    (hA : Integrable (fun x=>(v x)^r*(p x+q x)) μ) :
    Integrable (fun x=>v x*(p x-q x)) μ ∧
    (∫ x,|v x*(p x-q x)| ∂μ)≤
      (∫ x,(v x)^r*(p x+q x) ∂μ)^(1/r)*(∫ x,|p x-q x| ∂μ)^(1-1/r) := by
  let D := fun x=>|p x-q x|
  let W := fun x=>(v x)^r*D x
  let A := fun x=>(v x)^r*(p x+q x)
  have hD : Integrable D μ := (hp.sub hq).abs
  have hW0 : ∀ᵐ x ∂μ,0≤W x := ae_of_all _ (fun x=>mul_nonneg (Real.rpow_nonneg (hv0 x).le _) (abs_nonneg _))
  have hWA : ∀ᵐ x ∂μ,W x≤A x := by
    filter_upwards [hp0,hq0] with x hx hy
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hv0 x).le _)
    apply abs_le.mpr; constructor <;> linarith
  have hW : Integrable W μ := by
    apply hA.mono' ((hv.pow_const r).aestronglyMeasurable.mul hD.aestronglyMeasurable)
    filter_upwards [hWA,hW0] with x hx hz
    change ‖W x‖ ≤ A x
    simpa only [Real.norm_of_nonneg hz] using hx
  have ht : 0<1/r := by positivity
  have ht1 : 1/r<1 := (div_lt_iff₀ (by linarith : 0<r)).2 (by linarith)
  have hD0 : ∀ᵐ x ∂μ,0≤D x := ae_of_all _ (fun _=>abs_nonneg _)
  have hgeom := LSV.integrable_weighted_geometric_mean W D (1/r) ht.le ht1.le hW hD hW0 hD0
  have hEq : (fun x=>(W x)^(1/r)*(D x)^(1-1/r))=fun x=>v x*D x := by
    funext x
    by_cases hz : D x=0
    · have hWz : W x = 0 := by simp [W, hz]
      rw [hWz, hz, Real.zero_rpow ht.ne', zero_mul, mul_zero]
    · have hpos : 0<D x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
      have hr0 : r≠0 := by linarith
      dsimp [W]
      rw [Real.mul_rpow (Real.rpow_nonneg (hv0 x).le _) hpos.le,← Real.rpow_mul (hv0 x).le]
      have hrr : r*(1/r)=1 := by field_simp
      have he : 1/r+(1-1/r)=1 := by ring
      rw [hrr,Real.rpow_one,mul_assoc,← Real.rpow_add hpos,he,Real.rpow_one]
  have hAbs : (fun x=>|v x*(p x-q x)|)=fun x=>v x*D x := by
    funext x
    rw [abs_mul, abs_of_pos (hv0 x)]
  rw [hEq] at hgeom
  have hI : Integrable (fun x=>v x*(p x-q x)) μ := by
    apply hgeom.mono' (hv.aestronglyMeasurable.mul (hp.sub hq).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖v x * (p x - q x)‖ ≤ v x * D x
      rw [Real.norm_eq_abs, congrFun hAbs x]
  refine ⟨hI,?_⟩
  have hbound := LSV.integral_weighted_geometric_mean_le W D (1/r) ht ht1 hW hD hW0 hD0
  rw [hEq] at hbound
  rw [hAbs]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg_of_ae hW0) (integral_mono_ae hW hA hWA) ht.le)
    (Real.rpow_nonneg (integral_nonneg_of_ae hD0) _))
end
end LSV.FluxEstimates
