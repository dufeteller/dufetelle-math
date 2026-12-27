/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Bounded multipliers on a measure space

Almost-everywhere convergence preserves a common scalar bound. A varying
sequence of bounded multipliers preserves strong L¹ convergence of the
products when the multipliers converge almost everywhere.
-/

open MeasureTheory Filter
open scoped Topology

namespace LSV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A uniform a.e. coefficient bound passes to the a.e. limit. -/
theorem ae_bound_of_ae_tendsto (an : ℕ → Ω → ℝ) (a : Ω → ℝ) (C : ℝ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |an n x| ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x))) :
    ∀ᵐ x ∂μ, |a x| ≤ C := by
  filter_upwards [ae_all_iff.mpr hb,ht] with x hx htx
  exact le_of_tendsto (htx.abs) (Eventually.of_forall hx)

/-- Strong L¹ stability under varying uniformly bounded multipliers.
The common dominator needed for the second term is DERIVED as 2C|p|;
it is not an assumption on the approximating densities. -/
theorem bounded_multiplier_L1_of_ae_bound (pn an : ℕ → Ω → ℝ) (p a : Ω → ℝ) (C : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (han : ∀ n, AEStronglyMeasurable (an n) μ) (ha : AEStronglyMeasurable a μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |an n x| ≤ C)
    (hat : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x)))
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => a x*p x) μ ∧
    Tendsto (fun n => ∫ x, |an n x*pn n x-a x*p x| ∂μ) atTop (𝓝 0) := by
  have hab := ae_bound_of_ae_tendsto an a C hb hat
  have hb' (n : ℕ) : ∀ᵐ x ∂μ, ‖an n x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb n
  have ha' : ∀ᵐ x ∂μ, ‖a x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hab
  have hi := hp.bdd_mul ha ha'
  refine ⟨hi,?_⟩
  have hd (n : ℕ) : Integrable (fun x => |(an n x-a x)*p x|) μ := by
    have hh : Integrable (fun x => (an n x-a x)*p x) μ := by
      convert (hp.bdd_mul (han n) (hb' n)).sub hi using 1
      funext x; simp only [Pi.sub_apply]; ring
    exact hh.abs
  have htail : Tendsto (fun n => ∫ x, |(an n x-a x)*p x| ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => (2*C)*|p x|)
      (fun n => continuous_abs.comp_aestronglyMeasurable
        (show AEStronglyMeasurable (fun x => (an n x-a x)*p x) μ from ((han n).sub ha).mul hp.aestronglyMeasurable))
      (hp.abs.const_mul (2*C))
      (fun n => by
        filter_upwards [hb n,hab] with x hx hy
        simp only [Real.norm_eq_abs,abs_abs,abs_mul]
        have hsub := abs_sub (an n x) (a x)
        exact mul_le_mul_of_nonneg_right (by linarith : |an n x-a x| ≤ 2*C) (abs_nonneg _))
      (hat.mono (fun x hx => by
        have hh := ((hx.sub_const (a x)).mul_const (p x)).abs
        simpa using hh))
    simpa using ht
  have hbound (n : ℕ) : (∫ x, |an n x*pn n x-a x*p x| ∂μ) ≤
      C*(∫ x, |pn n x-p x| ∂μ)+(∫ x, |(an n x-a x)*p x| ∂μ) := by
    have hl : Integrable (fun x => |an n x*pn n x-a x*p x|) μ :=
      (((hpn n).bdd_mul (han n) (hb' n)).sub hi).abs
    have hr₁ : Integrable (fun x => C*|pn n x-p x|) μ := ((hpn n).sub hp).abs.const_mul C
    have hr₂ : Integrable (fun x => |(an n x-a x)*p x|) μ := hd n
    rw [← integral_const_mul,← integral_add hr₁ hr₂]
    apply integral_mono_ae hl (hr₁.add hr₂)
    filter_upwards [hb n] with x hx
    have he : an n x*pn n x-a x*p x = an n x*(pn n x-p x)+(an n x-a x)*p x := by ring
    rw [he]
    have hh := abs_add_le (an n x*(pn n x-p x)) ((an n x-a x)*p x)
    rw [abs_mul] at hh
    have hm := mul_le_mul_of_nonneg_right hx (abs_nonneg (pn n x-p x))
    simp only [Pi.add_apply]
    linarith
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hbound
    (by simpa using (hpt.const_mul C).add htail)

set_option linter.unusedVariables false in
/-- Historical formulation with an explicit nonnegativity premise for the
multiplier bound. The general result uses the almost-everywhere bounds directly. -/
theorem bounded_multiplier_L1 (pn an : ℕ → Ω → ℝ) (p a : Ω → ℝ) (C : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (han : ∀ n, AEStronglyMeasurable (an n) μ) (ha : AEStronglyMeasurable a μ)
    (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ x ∂μ, |an n x| ≤ C)
    (hat : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x)))
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => a x*p x) μ ∧
    Tendsto (fun n => ∫ x, |an n x*pn n x-a x*p x| ∂μ) atTop (𝓝 0) :=
  bounded_multiplier_L1_of_ae_bound pn an p a C hpn hp han ha hb hat hpt

end
end LSV
