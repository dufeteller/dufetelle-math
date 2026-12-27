/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootEnergy

/-!
# L² convergence of the moving dual tests for weak gradient limits
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)

structure MovingProbe {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop where
  seq : ∀ n, MemLp (fn n) 2 μ
  limit : MemLp f 2 μ
  square : Tendsto (fun n => ∫ z, (fn n z-f z)^2 ∂μ) atTop (𝓝 0)

namespace MovingProbe
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {fn : ℕ → Ω → ℝ}
  {f g : Ω → ℝ} {a : ℕ → Ω → ℝ} {K : ℝ}

theorem dominated (hm : ∀ n, Measurable (fn n)) (hf : Measurable f) (hg : MemLp g 2 μ)
    (hb : ∀ n, ∀ᵐ z ∂μ, |fn n z| ≤ g z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => fn n z) atTop (𝓝 (f z))) : MovingProbe μ fn f := by
  have hh : ∀ᵐ z ∂μ, |f z| ≤ g z := by
    filter_upwards [ht,ae_all_iff.2 hb] with z hz hz'
    exact le_of_tendsto hz.abs (Eventually.of_forall hz')
  refine ⟨fun n => hg.mono' (hm n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb n),
    hg.mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hh),?_⟩
  have he : (∫ _ : Ω, (0:ℝ) ∂μ) = 0 := by simp
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun z => 4*g z^2)
  · exact fun n => (((hm n).sub hf).pow_const 2).aestronglyMeasurable
  · exact hg.integrable_sq.const_mul _
  · intro n
    filter_upwards [hb n,hh] with z hz hv
    have hu := (abs_sub _ _).trans (add_le_add hz hv)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (fn n z-f z),pow_le_pow_left₀ (abs_nonneg _) hu 2]
  filter_upwards [ht] with z hz
  simpa using (hz.sub_const (f z)).pow 2

theorem pairing (h : MovingProbe μ fn f) (_hk : 0 < K)
    (hg : ∀ n, MemLp (a n) 2 μ ∧ (∫ z, a n z^2 ∂μ) ≤ K) :
    Tendsto (fun n => ∫ z, a n z*fn n z ∂μ - ∫ z, a n z*f z ∂μ) atTop (𝓝 0) := by
  have ht := (h.square.const_mul K).sqrt
  rw [mul_zero,sqrt_zero] at ht
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) ht
  rw [Real.norm_eq_abs,← integral_sub (square_product (hg n).1 (h.seq n))
    (square_product (hg n).1 h.limit)]
  let d := fn n-f
  have hd : MemLp d 2 μ := (h.seq n).sub h.limit
  have hb := integral_product_bound (hg n).1.integrable_sq hd.integrable_sq
    ((hg n).1.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    (ae_of_all _ fun _ => ⟨sq_nonneg _,sq_nonneg _,(mul_pow _ _ 2).le⟩)
  simp_rw [← mul_sub]
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (hb.2.trans (mul_le_mul_of_nonneg_right (hg n).2
    (integral_nonneg fun _ => sq_nonneg _)))

end MovingProbe

end
end LSV.Calibration.CIR
