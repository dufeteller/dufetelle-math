/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SpatialDerivatives
import LSV.Interval.Envelope
import LSV.ScalarWholeLineUniqueness
import LSV.ScalarWeightedNarrowLimit

/-!
# Evolution in the price law with the potential frozen

The time of the family and the time of the price distribution can be
different. This is the first of two increments of the temporal pairing.
The original scalar equation applies directly to the compact deviation.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

def Model.priceAverage (d : Model) (Q : ℝ → ProbabilityMeasure ℝ)
    (g : ℝ → ℝ) (s : ℝ) :=
  ∫ x, d.a (s,x)/2 * g x ∂(Q s : Measure ℝ)

theorem Target.priceAverage_bound (H : Target d) (Q : ℝ → ProbabilityMeasure ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 d.T) {g : ℝ → ℝ} {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) :
    ‖d.priceAverage Q g s‖ ≤ H.amax / 2 * M := by
  have hh (x : ℝ) : ‖d.a (s,x)/2 * g x‖ ≤ H.amax / 2 * M := by
    rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (H.abs_le _ hs x) (by norm_num))
      (hb x) (norm_nonneg _) (half_pos (H.amin_pos.trans_le H.ordered)).le
  have h := norm_integral_le_of_norm_le_const (μ := (Q s : Measure ℝ)) (ae_of_all _ hh)
  simpa only [Model.priceAverage,probReal_univ,mul_one] using h

theorem Target.priceAverage_integrable (H : Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hc : Continuous Q) {g : ℝ × ℝ → ℝ} (hm : Measurable g)
    {a : ℝ} (ha : 0 ≤ a) {M : ℝ} (hb : ∀ s ∈ Icc a d.T, ∀ x, ‖g (s,x)‖ ≤ M) :
    IntegrableOn (fun s => d.priceAverage Q (fun x => g (s,x)) s) (Icc a d.T) := by
  have hm' := scalar_narrow_pairing_measurable Q hc (fun z => d.a z/2*g z)
    ((d.ma.div_const 2).mul hm)
  refine Integrable.of_bound hm'.aestronglyMeasurable (H.amax / 2 * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact H.priceAverage_bound Q ⟨ha.trans hs.1,hs.2⟩ (hb s hs)

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def spatial (x : ℝ) :=
  deriv (deriv (A.deviation v)) x - deriv (A.deviation v) x

include hφ in
theorem spatial_formula (x : ℝ) : A.spatial v x =
    A.scale * (A.secondMean φ v x - (A.firstMean φ v x)^2) - A.scale * A.firstMean φ v x := by
  rw [spatial,A.spatial_dxx φ hφ,A.spatial_dx φ hφ]

include hφ in
theorem spatial_regular :
    Continuous (A.spatial v) ∧ HasCompactSupport (A.spatial v) := by
  obtain ⟨hs,hk⟩ := A.spatial_test φ hφ v
  have h₁ := (contDiff_infty_iff_deriv.mp hs).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ⟨h₂.continuous.sub h₁.continuous,hk.deriv.deriv.sub hk.deriv⟩

include hφ in
theorem scalar_increment (H : Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hq : HasScalarScoreDensityCurve Q d.a d.T) :
    IntegrableOn (d.priceAverage Q (A.spatial v)) (Icc 0 d.T) ∧
    ∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T, s ≤ t →
      (∫ x, A.psi v x ∂(Q t : Measure ℝ)) - (∫ x, A.psi v x ∂(Q s : Measure ℝ)) =
        ∫ r in Ioc s t, d.priceAverage Q (A.spatial v) r := by
  obtain ⟨hc,_,_,_,_,_,_,heq⟩ := hq
  obtain ⟨hs,hk⟩ := A.spatial_test φ hφ v
  obtain ⟨hsc,hsk⟩ := A.spatial_regular φ hφ v
  obtain ⟨C,hC⟩ := hsk.exists_bound_of_continuous hsc
  have hi : IntegrableOn (d.priceAverage Q (A.spatial v)) (Icc 0 d.T) :=
    H.priceAverage_integrable hc (g := fun w => A.spatial v w.2)
      (hsc.measurable.comp measurable_snd) le_rfl (fun _ _ => hC)
  have hh (s : ℝ) (hs' : s ∈ Icc 0 d.T) :
      (∫ x, A.psi v x ∂(Q s : Measure ℝ)) - A.psi 0 0 =
      (∫ x, A.deviation v x ∂(Q 0 : Measure ℝ)) +
        ∫ r in Ioc 0 s, d.priceAverage Q (A.spatial v) r := by
    have he := heq (A.deviation v) hs hk s hs'
    rw [intervalIntegral.integral_of_le hs'.1] at he
    refine Eq.trans ?_ he
    unfold deviation
    rw [integral_sub (A.psi_integrable (Q s) v) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  refine ⟨hi,fun s hs' t ht hst => ?_⟩
  rw [← primitive_increment hi hs' ht hst]
  linarith [hh s hs',hh t ht]

end Family
end
end LSV.Interval
