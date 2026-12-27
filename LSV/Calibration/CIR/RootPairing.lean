/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakSquare
import Foundations.MeasureTheory.DensityRoots

/-!
# Pairings of square roots of strongly converging densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem square_product {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => f z * g z) μ :=
  (integral_product_bound hf.integrable_sq hg.integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => ⟨sq_nonneg _,sq_nonneg _,(mul_pow _ _ 2).le⟩)).1

theorem square_root {p : Ω → ℝ} (hp : Integrable p μ) (h : ∀ᵐ z ∂μ, 0 ≤ p z) :
    MemLp (fun z => √(p z)) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    (continuous_sqrt.comp_aestronglyMeasurable hp.aestronglyMeasurable)).mpr ?_
  exact hp.congr (h.mono fun _ hz => (sq_sqrt hz).symm)

theorem root_distance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a-√b)^2 ≤ |a-b| := by
  have hh := density_root_distance_power_le a b 2 ha hb (by norm_num)
  rw [← sqrt_eq_rpow,← sqrt_eq_rpow,Real.rpow_two,sq_abs] at hh
  exact hh

theorem sqrt_pairing {p : ℕ → Ω → ℝ} {q f : Ω → ℝ}
    (hp : ∀ n, Integrable (p n) μ) (hq : Integrable q μ)
    (hp' : ∀ n, ∀ᵐ z ∂μ, 0 ≤ p n z) (hq' : ∀ᵐ z ∂μ, 0 ≤ q z)
    (hs : Tendsto (fun n => ∫ z, |p n z - q z| ∂μ) atTop (𝓝 0)) (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ z, √(p n z) * f z ∂μ) atTop (𝓝 (∫ z, √(q z)*f z ∂μ)) := by
  have ht := (hs.mul_const (∫ z, f z^2 ∂μ)).sqrt
  rw [zero_mul,sqrt_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq,← integral_sub (square_product (square_root (hp n) (hp' n)) hf)
    (square_product (square_root hq hq') hf)]
  refine lt_of_le_of_lt ?_ hn
  have hg := (square_root (hp n) (hp' n)).sub (square_root hq hq')
  have hh := integral_product_bound ((hp n).sub hq).abs hf.integrable_sq
    (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (by
      filter_upwards [hp' n,hq'] with z hz hz'
      refine ⟨abs_nonneg _,sq_nonneg _,?_⟩
      simp only [Pi.mul_apply,Pi.sub_apply,mul_pow]
      exact mul_le_mul_of_nonneg_right (root_distance hz hz') (sq_nonneg _))
  simp only [Pi.mul_apply,Pi.sub_apply] at hh
  simp_rw [← sub_mul]
  exact (sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt hh.2)

end
end LSV.Calibration.CIR
