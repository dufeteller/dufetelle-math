/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootTest

/-!
# Passing to the limit in the time derivative against a moving square-root weight
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}


open V5 (mesh mesh_pos mesh_limit)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p g : ℕ → Ω → ℝ} {q f G : Ω → ℝ} {K M : ℝ}

theorem testing_limit (hk : 0 < K)
    (hi : ∀ n, Integrable (p n) μ) (hj : Integrable q μ)
    (hp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ p n z) (hq : ∀ᵐ z ∂μ, 0 ≤ q z)
    (ht : Tendsto (fun n => ∫ z, |p n z - q z| ∂μ) atTop (𝓝 0))
    (hg : ∀ n, MemLp (g n) 2 μ ∧ (∫ z, g n z^2 ∂μ) ≤ K)
    (hG : MemLp G 2 μ)
    (hl : ∀ u : Ω → ℝ, MemLp u 2 μ →
        Tendsto (fun n => ∫ z, g n z * u z ∂μ) (Ultrafilter.of atTop : Ultrafilter ℕ)
          (𝓝 (∫ z, G z*u z ∂μ)))
    (hf : MemLp f 2 μ) (hb : ∀ z, |f z| ≤ M) :
    Integrable (fun z => G z * (√(q z)*f z)) μ ∧
    Tendsto (fun n => ∫ z, g n z * (√(p n z+mesh n)*f z) ∂μ)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (∫ z, G z * (√(q z)*f z) ∂μ)) := by
  let D (n : ℕ) (z : Ω) := √(p n z+mesh n)*f z - √(q z)*f z
  have ha (n : ℕ) := test_distance (hi n) hj (hp n) hq hf hb (mesh_pos n).le
  have hu := root_test hj hq hf hb (le_refl 0)
  simp only [add_zero] at hu
  have hv := (((ht.mul_const (M^2)).add (mesh_limit.mul_const (∫ z, f z^2 ∂μ))).const_mul K).sqrt
  rw [zero_mul,zero_mul,zero_add,mul_zero,sqrt_zero] at hv
  have hd : Tendsto (fun n => ∫ z, g n z * D n z ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hv
    have hh := (integral_product_bound (hg n).1.integrable_sq (ha n).1.integrable_sq
      ((hg n).1.aestronglyMeasurable.mul (ha n).1.aestronglyMeasurable)
      (ae_of_all _ fun _ => ⟨sq_nonneg _,sq_nonneg _,(mul_pow _ _ 2).le⟩)).2
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (hh.trans (mul_le_mul (hg n).2 (ha n).2
      (integral_nonneg fun _ => sq_nonneg _) hk.le))
  have hs := (hl _ hu).add (hd.mono_left (Ultrafilter.of_le atTop))
  rw [add_zero] at hs
  refine ⟨square_product hG hu,hs.congr' (Eventually.of_forall fun n => ?_)⟩
  rw [← integral_add (square_product (hg n).1 hu) (square_product (hg n).1 (ha n).1)]
  apply integral_congr_ae
  filter_upwards with z
  ring

end Fisher

end
end LSV.Calibration.CIR
