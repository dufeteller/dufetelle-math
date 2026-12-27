/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.NonnegativeFatouMovingBound
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Testing pointwise limits with the signed logarithmic time score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Signed
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {f h : Ω → ℝ} {g : ℕ → Ω → ℝ} {K δ ε : ℝ}


def excess (δ x y : ℝ) := max 0 (|x*y|-δ*y^2)

theorem excess_bound (hd : 0 < δ) (x y : ℝ) :
    0 ≤ excess δ x y ∧ excess δ x y ≤ x^2/δ := by
  refine ⟨le_max_left _ _,max_le (by positivity) ?_⟩
  rw [le_div_iff₀ hd,abs_mul]
  have h := sq_nonneg (|x|-δ*|y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
  nlinarith [sq_nonneg x,sq_nonneg (δ*y)]

theorem excess_limit (hd : 0 < δ)
    (hh : MemLp h 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 0)) :
    (∀ n, Integrable (fun z => excess δ (h z) (g n z)) μ) ∧
    Tendsto (fun n => ∫ z, excess δ (h z) (g n z) ∂μ) atTop (𝓝 0) := by
  have hi := ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh).div_const δ
  have hm (n : ℕ) : AEStronglyMeasurable (fun z => excess δ (h z) (g n z)) μ :=
    aestronglyMeasurable_const.sup (((hh.aestronglyMeasurable.mul (hg n).aestronglyMeasurable).norm).sub
      (((hg n).aestronglyMeasurable.pow 2).const_mul δ))
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖excess δ (h z) (g n z)‖ ≤ h z^2/δ := by
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (excess_bound hd _ _).1]
      exact (excess_bound hd _ _).2
  refine ⟨fun n => hi.mono' (hm n) (hb n),?_⟩
  rw [← MeasureTheory.integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ hm hi hb ?_
  filter_upwards [hl] with z hz
  have hc : Continuous (excess δ (h z)) := by unfold excess; fun_prop
  simpa [Function.comp_def,excess] using (hc.tendsto 0).comp hz

theorem vanishing (hk : 0 < K) (hh : MemLp h 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ ∧ (∫ z, g n z^2 ∂μ) ≤ K)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, h z*g n z ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/2/K
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨hi,ht⟩ := excess_limit hd hh (fun n => (hg n).1) hl
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn
  have hj := (memLp_two_iff_integrable_sq (hg n).1.aestronglyMeasurable).mp (hg n).1
  rw [Real.dist_eq,sub_zero,← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le ((hi n).add (hj.const_mul δ))
    (ae_of_all _ fun z => ?_))
  · simp only [Pi.add_apply]
    rw [integral_add (hi n) (hj.const_mul δ),integral_const_mul]
    have heq : δ*K=ε/2 := div_mul_cancel₀ _ hk.ne'
    linarith only [hn,heq,mul_le_mul_of_nonneg_left (hg n).2 hd.le]
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

theorem pair_limit (hk : 0 < K) (hh : MemLp h 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ ∧ (∫ z, g n z^2 ∂μ) ≤ K)
    (hf : AEStronglyMeasurable f μ)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    MemLp f 2 μ ∧ (∫ z, f z^2 ∂μ) ≤ K ∧
    Tendsto (fun n => ∫ z, h z*g n z ∂μ) atTop (𝓝 (∫ z, h z*f z ∂μ)) := by
  have hi (n : ℕ) := (memLp_two_iff_integrable_sq
    (hg n).1.aestronglyMeasurable).mp (hg n).1
  obtain ⟨hj,hb⟩ := LSV.nonnegative_fatou_bound (fun n z => (g n z)^2)
    (fun z => f z^2) K hi (hf.pow 2) (fun n => ae_of_all _ fun z => sq_nonneg _)
    (ae_of_all _ fun z => sq_nonneg _) (fun n => (hg n).2) (hl.mono fun z hz => hz.pow 2)
  have ht := (memLp_two_iff_integrable_sq hf).mpr hj
  refine ⟨ht,hb,?_⟩
  have hs : Tendsto (fun n => ∫ z, h z*(g n z-f z) ∂μ) atTop (𝓝 0) := by
    refine vanishing (g := fun n z => g n z-f z) (show 0 < 4*K by positivity) hh
      (fun n => ⟨(hg n).1.sub ht,?_⟩) (hl.mono fun z hz => ?_)
    · have hp := (hg n).1.sub ht
      refine (integral_mono ((memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp)
        (((hi n).add hj).const_mul 2) (fun z => ?_)).trans ?_
      · simp only [Pi.sub_apply,Pi.add_apply]
        nlinarith [sq_nonneg (g n z + f z)]
      · simp only [Pi.add_apply]
        rw [integral_const_mul,integral_add (hi n) hj]
        linarith [(hg n).2]
    · simpa using hz.sub_const (f z)
  have he (n : ℕ) : (∫ z, h z*(g n z-f z) ∂μ) =
      (∫ z, h z*g n z ∂μ) - (∫ z, h z*f z ∂μ) := by
    simp_rw [mul_sub]
    exact integral_sub (hh.integrable_mul (hg n).1) (hh.integrable_mul ht)
  simp_rw [he] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hs.norm)

end Signed
end
end LSV.Calibration.CIR
