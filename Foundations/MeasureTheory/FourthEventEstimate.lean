/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.FourthSimpleEstimate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourth moment estimate via bounded simple approximations of the initial observable. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}

variable [IsProbabilityMeasure P] {X : ℝ → Ω → E} {f : E → ℝ} {Y : ℝ → Ω → ℝ}
  {h M K L : ℝ}

/-- Center the fourth powers on the observed initial value, using only
eventwise identities for deterministic centers. -/
theorem fourth_estimate_of_event_bounds (hh : 0 < h) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hX : ∀ t ∈ Icc 0 h, Measurable (X t)) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ L)
    (hY : ∀ u ∈ Ioc 0 h, Integrable (Y u) P ∧ (∫ ω, Y u ω ∂P) ≤ M)
    (he : ∀ (A : Set E), MeasurableSet A → ∀ a : ℝ,
      let m := fun u => ∫ ω in X 0 ⁻¹' A, (f (X u ω) - a)^4 ∂P
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 h) ∧
        (∀ t ∈ Icc 0 h, m t - m 0 = ∫ u in Ioc 0 t, g u) ∧
        ∀ u ∈ Ioc 0 h, g u ≤ m u / (2*h) + K*h*(∫ ω in X 0 ⁻¹' A, Y u ω ∂P))
    : (∫⁻ ω, ENNReal.ofReal ((f (X h ω)-f (X 0 ω))^4) ∂P) ≤
        ENNReal.ofReal (2*(K*M)*h^2) := by
  let p := hf.stronglyMeasurable.approxBounded L
  have hp (n : ℕ) (x : E) : ‖p n x‖ ≤ L :=
    hf.stronglyMeasurable.norm_approxBounded_le hL n x
  have ht (x : E) : Tendsto (fun n => p n x) atTop (𝓝 (f x)) :=
    hf.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hb x)
  have h₀ := hX 0 (left_mem_Icc.mpr hh.le)
  have h₁ := hX h (right_mem_Icc.mpr hh.le)
  let m := fun t (g : E → ℝ) => ∫ ω, (f (X t ω) - g (X 0 ω))^4 ∂P
  have hconv (t : ℝ) (hx : Measurable (X t)) :
      Tendsto (fun n => m t (p n)) atTop (𝓝 (m t f)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (L+L)^4)
      (fun n => (((hf.comp hx).sub ((p n).measurable.comp h₀)).pow_const 4).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hp n _))) _
    exact (tendsto_const_nhds.sub (ht (X 0 ω))).pow 4
  have heq : m 0 f = 0 := by simp [m]
  have hi : Integrable (fun ω => (f (X h ω)-f (X 0 ω))^4) P := by
    refine Integrable.of_bound (((hf.comp h₁).sub (hf.comp h₀)).pow_const 4).aestronglyMeasurable
      ((L+L)^4) (ae_of_all _ fun ω => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he' : m h f ≤ 2*(m 0 f + K*M*h^2) :=
    le_of_tendsto_of_tendsto (hconv h h₁)
      (tendsto_const_nhds.mul ((hconv 0 h₀).add tendsto_const_nhds))
      (Eventually.of_forall fun n => fourth_estimate_simple hh hK hM hX hf hb hY he (p n) (hp n))
  rw [heq,zero_add,← mul_assoc] at he'
  exact he'

end DufetelleMath.MeasureTheory
