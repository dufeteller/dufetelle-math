/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedContraction

/-!
# Approximation of signed continuous compactly supported multipliers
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

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}

variable (hQ : Continuous Q)


theorem signed_difference (hδ : 0 < δ) (hf : Bdd f) (hg : Bdd g) :
    smoothed Q (fun z => f z-g z) δ = smoothed Q f δ - smoothed Q g δ := by
  ext ⟨s,x⟩
  have hc := (kernel_smooth δ).continuous
  have hk := kernel_compact hδ
  simp only [Pi.sub_apply,smoothed,averageLaw,scalarMeasureConvolution,mul_sub]
  rw [integral_sub (convolution_integrable hc hk (section_integrable hf s (Q s)) x)
    (convolution_integrable hc hk (section_integrable hg s (Q s)) x)]

include hQ in
theorem smooth_sub_at {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hr : Tendsto ρ atTop (𝓝 0))
    (hf : Multiplier T f) (hg : Multiplier T g) :
    Tendsto (fun n => gap T (smoothed Q (fun z => f z-g z) (ρ n))
      (exactDensity q (fun z => f z-g z))) atTop (𝓝 0) := by
  have ht := (smooth_convergence_at q hρ hr hQ hf).add (smooth_convergence_at q hρ hr hQ hg)
  rw [zero_add] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht
  rw [signed_difference (hρ n) hf.bound hg.bound]
  have hi := smooth_integrable hQ hf (hρ n)
  have hj := smooth_integrable hQ hg (hρ n)
  have ha := exact_integrable q hQ hf
  have hb := exact_integrable q hQ hg
  have he : exactDensity q (fun z => f z-g z) = exactDensity q f - exactDensity q g :=
    funext fun _ => mul_sub ..
  rw [he]
  refine le_trans ?_ (integral_add (hi.sub ha).abs (hj.sub hb).abs).le
  apply integral_mono ((hi.sub hj).sub (ha.sub hb)).abs ((hi.sub ha).abs.add (hj.sub hb).abs)
  intro z
  simp only [Pi.sub_apply,Pi.add_apply,sub_sub_sub_comm (smoothed Q f (ρ n) z)
    (smoothed Q g (ρ n) z)]
  exact abs_sub _ _

include hQ in
theorem smooth_sub (hf : Multiplier T f) (hg : Multiplier T g) :
    Tendsto (fun n => gap T (smoothed Q (fun z => f z-g z) (mesh n))
      (exactDensity q (fun z => f z-g z))) atTop (𝓝 0) :=
  smooth_sub_at q hQ mesh_pos mesh_limit hf hg

include hQ in
theorem smooth_compact_at {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hr : Tendsto ρ atTop (𝓝 0))
    (ha : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => gap T (smoothed Q g (ρ n)) (exactDensity q g)) atTop (𝓝 0) := by
  obtain ⟨K,hk⟩ := hs.exists_bound_of_continuous ha
  have hp := (norm_nonneg _).trans (hk 0)
  have hb : Bdd g := ⟨ha.measurable,K,hp,hk⟩
  have h₁ : Multiplier T (fun _ => K) := ⟨Bdd.const K,fun _ => hp,fun _ _ => continuous_const⟩
  have h₂ : Multiplier T (fun z => K-g z) := ⟨(Bdd.const _).sub hb,
    fun z => sub_nonneg.mpr ((le_abs_self _).trans (hk z)),
    fun _ _ => continuous_const.sub (ha.comp (continuous_const.prodMk continuous_id))⟩
  simpa only [sub_sub_cancel] using smooth_sub_at q hQ hρ hr h₁ h₂

include hQ in
theorem smooth_compact (ha : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => gap T (smoothed Q g (mesh n)) (exactDensity q g)) atTop (𝓝 0) :=
  smooth_compact_at q hQ mesh_pos mesh_limit ha hs

end Fisher

end
end LSV.Calibration.CIR
