/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.Frequency
import LSV.Calibration.Comparison.TotalVariation

/-!
# Exponential flux comparison from the variation of joint laws
This application uses Romain Dufetelle’s DufetelleMath 2.4.0 and the V5
normalization in *Exact Calibration of Local Stochastic Volatility Models*,
§2.1–2.2 (https://doi.org/10.5281/zenodo.25661614).

The comparison constant is independent of the time scale, the two reference
measures and the choice of conditional densities. The variation used here is
the mass of the full variation measure. The exponent in the decay rate is
multiplied by `min (1 - 1/h) ((1 - 1/(2*h)) * (1 - 1/β))`.
-/

open MeasureTheory Set
open LSV.Calibration LSV.Calibration.Comparison

set_option autoImplicit false

namespace LSV.Examples

private theorem interpolate_le_exp
    {α L δ K A c t : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hLK : L ≤ K) (hδ : 0 ≤ δ) (hdecay : δ ≤ A * Real.exp (-c / t)) :
    interpolate α L δ ≤ K ^ (1 - α) * A ^ α * Real.exp (-(α * c) / t) := by
  unfold interpolate
  refine (mul_le_mul (Real.rpow_le_rpow hL hLK (sub_nonneg.mpr hα'))
    (Real.rpow_le_rpow hδ hdecay hα) (Real.rpow_nonneg hδ _)
    (Real.rpow_nonneg (hL.trans hLK) _)).trans ?_
  rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul,
    show -c / t * α = -(α * c) / t by ring, mul_assoc]

/-- A uniform Lyapunov bound and exponentially small joint total variation
imply an exponentially small integrated flux, at a strictly positive rate
smaller than the rate of the total variation. -/
theorem integrated_flux_exp_of_joint_tv
    {d : V5.Data} {P : V5.Potential d} {D : V5.Directions d}
    (T : V5.Target d) (B : V5.Bounds P D) {β A c : ℝ} (K : ℝ)
    (hb : B.h < β) (htop : (β : WithTop ℝ) < B.betaMax)
    (hA : 0 ≤ A) (hc : 0 < c) :
    0 < fluxExponent B.h β * c ∧ fluxExponent B.h β * c < c ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∀ (ν : Measure (ℝ × ℝ)) [SFinite ν] (μ : Measure d.I) [SFinite μ]
        (f g : (ℝ × ℝ) × d.I → ℝ), Measurable f → Measurable g →
      Integrable f (ν.prod μ) → Integrable g (ν.prod μ) →
      (∀ᵐ u ∂ν, (observation (d := d) μ f g u).Admissible P) →
      Integrable (fun u => (observation (d := d) μ f g u).lyapunov P) ν →
      (∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν) ≤ K →
      (SignedMeasure.totalVariation
        ((ν.prod μ).withDensityᵥ f - (ν.prod μ).withDensityᵥ g)).real univ ≤
        A * Real.exp (-c / t) →
      Integrable (fun u => ((observation (d := d) μ f g u).pair P 1).fluxGap) ν ∧
      (∫ u, ((observation (d := d) μ f g u).pair P 1).fluxGap ∂ν) ≤
        C * K ^ (1 - fluxExponent B.h β) * A ^ (fluxExponent B.h β) *
          Real.exp (-(fluxExponent B.h β * c) / t) := by
  obtain ⟨hα, h₁, h₂, h₃⟩ := fluxExponent_bounds B.one_lt hb
  have hα' := (h₁.trans h₂).trans_lt h₃
  obtain ⟨C, hC, h⟩ := v5_density_flux_stability_tv T B hb htop
  refine ⟨mul_pos hα hc, mul_lt_of_lt_one_left hc hα', C, hC, ?_⟩
  intro t _ ν _ μ _ f g hf hg hif hig ha hi hK htv
  obtain ⟨hint, hflux⟩ := h ν μ f g hf hg hif hig ha hi
  have hL : 0 ≤ ∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ha] with u hu
    have hr (y : d.I) : 0 ≤ P.R (u.1, y.val) :=
      zero_le_one.trans ((P.lower _ hu.time _ y.property).trans (P.upper _ hu.time _ y.property))
    exact add_nonneg
      (integral_nonneg fun y => mul_nonneg (hr y) (hu.first.nonneg y))
      (integral_nonneg fun y => mul_nonneg (hr y) (hu.second.nonneg y))
  refine ⟨hint, hflux.trans ?_⟩
  have he := interpolate_le_exp hα.le hα'.le hA hL hK measureReal_nonneg htv
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hC.le


open LSV.Calibration.Comparison.Frequency

/-- Two Fourier shifts suffice for a cosine with base-dependent amplitude.
The energy estimate is an explicit assumption on the two evolutions. -/
theorem cosine_conditional_law_eq {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] (p q : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (p x)] [∀ x, IsProbabilityMeasure (q x)]
    (a : X → ℝ) (b : ℝ) {δ C : ℝ} (hd : 0 ≤ δ) (hC : 0 ≤ C)
    (ha : ∀ x, |a x| ≤ δ) (small : 3*C*δ < 1-δ)
    (hm : ∀ k, AEStronglyMeasurable (fun x => gap (p x) (q x) k) m)
    (energy : ∀ k,
      let V := fun x y => 1 + a x * Real.cos (b*y)
      let u := fun x => gap (p x) (q x) k
      let e := fun x => error (p x) (q x) (tilted (V x) (p x)) (tilted (V x) (q x)) k
      Integrable (fun x => e x * u x) m ∧
      (∫ x, u x * u x ∂m) ≤ C * ∫ x, e x * u x ∂m) :
    p =ᵐ[m] q := by
  let V := fun x y => 1 + a x * Real.cos (b*y)
  have hV (x) : Measurable (V x) := by unfold V; fun_prop
  have hh (x y) : |a x * Real.cos (b*y)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (ha x)
  have hi (x) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable (V x) ν := by
    refine (integrable_const (1 + δ)).mono' (hV x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (by simp) (hh x y))
  refine law_eq_of_tilted_energy (ω := fun i : Bool => if i then b else -b)
    (w := fun _ => δ / 2) p q hC (fun _ => by positivity) ?_ hm V
    (fun x _ => (a x : ℂ) / 2) hV ?_ (fun x => hi x _) (fun x => hi x _) ?_ ?_ energy
  · rw [Fintype.sum_bool, add_halves]
    exact small
  · intro x y
    unfold V
    linarith [(abs_le.mp (hh x y)).1, mul_nonneg hC hd]
  · intro x i
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (ha x) (by norm_num)
  · intro x y
    simp only [V, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cos,
      Complex.cos, neg_mul]
    ring

end LSV.Examples
