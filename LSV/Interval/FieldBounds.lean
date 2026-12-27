/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FluxMeasurability

/-!
# Bounded globally Lipschitz fields of each of the three fluxes

The dependence on the positive starting time is explicit in the radius.
The size bound for the field itself is independent of that time.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]

theorem Observable.measurable_section (k : Observable d) (t x : ℝ) :
    Measurable (fun y => k.k (t,x,y)) :=
  k.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

namespace Window

variable (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)

theorem pairing_bound (B : Bounds P D) (j : FluxKind) (k : Observable d)
    (s : ℝ) (θ : ι → ℝ) (x : ℝ) :
    ‖W.pairing j k s θ x‖ ≤ k.bound := by
  have hh (y : ℝ) (hy : y ∈ d.I) : ‖k.k (W.time s,x,y)‖ ≤ k.bound :=
    k.le _ ⟨(W.family s).ht,hy⟩
  exact ((((W.family s).fibre θ x).subdensity B x j).test_bound
    (k.measurable_section _ _) k.nonneg (d.ae_factor.mono hh)).2

theorem pairing_integrable (B : Bounds P D) (j : FluxKind) (k : Observable d)
    (s : ℝ) (θ : ι → ℝ) :
    Integrable (W.pairing j k s θ) (Q s : Measure ℝ) :=
  Integrable.of_bound (W.pairing_section _ _ _ _).aestronglyMeasurable k.bound
    (ae_of_all _ (W.pairing_bound B j k s θ))

theorem field_bound (B : Bounds P D) (j : FluxKind) (k : Observable d)
    (s : ℝ) (θ : ι → ℝ) : ‖W.field Q j k s θ‖ ≤ k.bound := by
  have h := norm_integral_le_of_norm_le_const (μ := (Q s : Measure ℝ))
    (ae_of_all _ (W.pairing_bound B j k s θ))
  simpa only [probReal_univ,mul_one,field] using h

theorem field_lipschitz (B : Bounds P D) (j : FluxKind) (k : Observable d)
    (s : ℝ) (θ ψ : ι → ℝ) :
    ‖W.field Q j k s θ - W.field Q j k s ψ‖ ≤
      4 * k.bound * W.radius 1 * ‖θ - ψ‖ := by
  have h (x : ℝ) : ‖W.pairing j k s θ x - W.pairing j k s ψ x‖ ≤
      4 * k.bound * W.radius 1 * ‖θ - ψ‖ := by
    have hh (y : ℝ) (hy : y ∈ d.I) : ‖k.k (W.time s,x,y)‖ ≤ k.bound :=
      k.le _ ⟨(W.family s).ht,hy⟩
    refine ((W.family s).flux_lipschitz B θ ψ x j (k.measurable_section _ _) k.nonneg hh).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (W.bound_le s zero_le_one) (mul_nonneg (by norm_num) k.nonneg))
      (norm_nonneg _)
  rw [field,field,← integral_sub (W.pairing_integrable Q B j k s θ)
    (W.pairing_integrable Q B j k s ψ)]
  have he := norm_integral_le_of_norm_le_const (μ := (Q s : Measure ℝ))
    (f := fun x => W.pairing j k s θ x - W.pairing j k s ψ x) (ae_of_all _ h)
  simpa only [probReal_univ,mul_one] using he

/-- Each column is one factor, price or mixed part of a generator test. -/
def generator (k : ι → FluxKind → Observable d) (s : ℝ) (θ : ι → ℝ) (i : ι) :=
  W.field Q .physical (k i .physical) s θ + W.field Q .calibrated (k i .calibrated) s θ +
  W.field Q .mixed (k i .mixed) s θ

def size (k : ι → FluxKind → Observable d) (i : ι) :=
  (k i .physical).bound + (k i .calibrated).bound + (k i .mixed).bound

theorem generator_bound (B : Bounds P D) (k : ι → FluxKind → Observable d)
    (s : ℝ) (θ : ι → ℝ) : ‖W.generator Q k s θ‖ ≤ ‖size k‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hl : size k i ≤ ‖size k‖ :=
    (le_abs_self _).trans (norm_le_pi_norm (size k) i)
  apply le_trans _ hl
  unfold generator size
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (W.field_bound Q B _ _ _ _) (W.field_bound Q B _ _ _ _)))
    (W.field_bound Q B _ _ _ _))

theorem generator_lipschitz (B : Bounds P D) (k : ι → FluxKind → Observable d)
    (s : ℝ) (θ ψ : ι → ℝ) :
    ‖W.generator Q k s θ - W.generator Q k s ψ‖ ≤
      4 * ‖size k‖ * W.radius 1 * ‖θ - ψ‖ := by
  have hr := W.radius_nonneg zero_le_one
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hl : size k i ≤ ‖size k‖ :=
    (le_abs_self _).trans (norm_le_pi_norm (size k) i)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)) hr) (norm_nonneg (θ-ψ))
  apply le_trans _ he
  simp only [Pi.sub_apply,generator,add_sub_add_comm,size]
  have h (j : FluxKind) := W.field_lipschitz Q B j (k i j) s θ ψ
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h .physical) (h .calibrated))) (h .mixed))).trans_eq ?_
  ring

end Window
end
end LSV.Interval
