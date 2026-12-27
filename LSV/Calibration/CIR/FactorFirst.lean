/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorSquare
import LSV.Calibration.CIR.FactorDetermination

/-!
# The exact first factor moment for a general integrable initial law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)

variable {s : ℝ}


def secant (s y : ℝ) := (1-exp (-(y*s)))/s
def affineSecant (ν c d s y : ℝ) := (1-laplaceKernel c (y*d) ν s)/s

theorem secant_limit (y : ℝ) : Tendsto (fun s => secant s y) (𝓝[>] 0) (𝓝 y) := by
  have hd : HasDerivAt (fun s => exp (-(y*s))) (-y) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul y).neg.exp)
  have he := hasDerivAt_iff_tendsto_slope.mp (hd.const_sub 1)
  rw [show (fun s => secant s y) = slope (fun s => 1-exp (-(y*s))) 0 by
    funext s; simp [slope_def_field,secant]]
  simpa using he.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))

theorem secant_range (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) : secant s y ∈ Icc 0 y := by
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hy hs.le)))) hs.le,(div_le_iff₀ hs).mpr ?_⟩
  linarith [add_one_le_exp (-(y*s))]

theorem affine_range (hc : 0 < c) (hd : 0 < d) (hn : 0 < ν)
    (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    affineSecant ν c d s y ∈ Icc ((ν*c+y*d)/(1+(c+(ν*c+y*d))*s)) (ν*c+y*d) := by
  obtain ⟨h₁,h₂⟩ := one_minus hc (mul_nonneg hy hd.le) hn hs
  exact ⟨(le_div_iff₀ hs).mpr (by rw [div_mul_eq_mul_div];exact h₁),(div_le_iff₀ hs).mpr h₂⟩

theorem affine_limit (hc : 0 < c) (hd : 0 < d) (hn : 0 < ν) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun s => affineSecant ν c d s y) (𝓝[>] 0) (𝓝 (ν*c+y*d)) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun s => (ν*c+y*d)/(1+(c+(ν*c+y*d))*s)) (𝓝[>] 0)
      (𝓝 (ν*c+y*d)) := by
    simpa [Pi.div_def] using tendsto_const_nhds (x := ν*c+y*d) |>.div
      ((hi.const_mul (c+(ν*c+y*d))).const_add 1) (by simp)
  have hh := (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).mono fun _ hs =>
    affine_range hc hd hn hs hy
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

include H in
theorem secant_identity (hs : 0 < s) :
    Integrable (secant s) η ∧ Integrable (affineSecant ν c d s) μ ∧
    (∫ y, secant s y ∂η) = ∫ y, affineSecant ν c d s y ∂μ := by
  have hi := integrable_exp H.nonnegative hs.le
  have hj := H.kernel_integrable hs
  refine ⟨((integrable_const (1:ℝ)).sub hi).div_const _,
    ((integrable_const (1:ℝ)).sub hj).div_const _,?_⟩
  unfold secant affineSecant
  rw [integral_div,integral_div,integral_sub (integrable_const _) hi,
    integral_sub (integrable_const _) hj,← H.transform _ hs]
  simp [laplace]

include H in
theorem first_exact (hi : Integrable (fun y => y) μ) :
    Integrable (fun y => y) η ∧
    (∫ y, y ∂η) = ν*c + (∫ y, y ∂μ)*d := by
  let f (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n) : 0 < f n := by unfold f; positivity
  have ht : Tendsto f atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  let g (y : ℝ) := ν*c+y*d
  have hg : Integrable g μ := (integrable_const _).fun_add (hi.mul_const d)
  have ha (n : ℕ) := H.secant_identity (hp n)
  have hb (n : ℕ) : ∀ᵐ y ∂μ, ‖affineSecant ν c d (f n) y‖ ≤ g y := by
    filter_upwards [H.start] with y hy
    have hc := H.scale
    have hd := H.decay
    have hn := H.shape
    have hh := hp n
    obtain ⟨h₁,h₂⟩ := affine_range hc hd hn hh hy
    rw [Real.norm_of_nonneg (le_trans (by positivity) h₁)]
    exact h₂
  have hu (n : ℕ) : (∫ y, secant (f n) y ∂η) ≤ ∫ y, g y ∂μ := by
    rw [(ha n).2.2]
    exact (le_abs_self _).trans (norm_integral_le_of_norm_le hg (hb n))
  have hj : Integrable (fun y => y) η :=
    (LSV.nonnegative_fatou_bound (fun n => secant (f n)) (fun y => y) _
      (fun n => (ha n).1) (by fun_prop)
      (fun n => H.nonnegative.mono fun _ hy => (secant_range (hp n) hy).1)
      H.nonnegative hu (ae_of_all _ fun y => (secant_limit y).comp ht)).1
  have h₁ := tendsto_integral_of_dominated_convergence (fun y => y)
    (fun n => (ha n).1.aestronglyMeasurable) hj (fun n => H.nonnegative.mono fun _ hy => by
      rw [Real.norm_of_nonneg (secant_range (hp n) hy).1]
      exact (secant_range (hp n) hy).2) (ae_of_all _ fun y => (secant_limit y).comp ht)
  have h₂ := tendsto_integral_of_dominated_convergence g
    (fun n => (ha n).2.1.aestronglyMeasurable) hg hb
    (H.start.mono fun _ hy => (affine_limit H.scale H.decay H.shape hy).comp ht)
  refine ⟨hj,(tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => (ha n).2.2)) h₂).trans ?_⟩
  rw [integral_add (integrable_const _) (hi.mul_const d),integral_const,probReal_univ,one_smul,
    integral_mul_const]

end Transition
end
end LSV.Calibration.CIR
