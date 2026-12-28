/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import LSV.Calibration.Comparison.Frequency

/-!
# Dissipation of price Fourier modes

The log-price test exp((1/2 + i ξ)x) turns the price generator into
multiplication by -(ξ²+1/4)/2. Real and imaginary parts can be treated
separately. The time coefficient of the factor variance may be measurable.
-/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Calibration.Comparison.Frequency

theorem scalar_dissipation {T L : ℝ} (ht : 0 ≤ T)
    {f g b : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T) (hz : f 0 = 0)
    (hi : IntegrableOn (fun t => f t * g t) (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ b t ∧
      HasDerivAt f (-(L * g t + b t * f t) / 2) t) :
    (f T)^2 + L * (∫ t in Ioc 0 T, f t * g t) ≤ 0 := by
  have ha := hf.mul hf
  have he := ha.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht, Pi.mul_apply, Pi.mul_apply, hz, zero_mul,
    sub_zero, ← pow_two (f T)] at he
  have hd : IntegrableOn (deriv (f * f)) (Ioc 0 T) := ha.intervalIntegrable_deriv.1
  have hh : (∫ t in Ioc 0 T, deriv (f*f) t) ≤
      ∫ t in Ioc 0 T, (-L) * (f t * g t) := by
    refine integral_mono_ae hd (hi.const_mul _) ?_
    filter_upwards [h] with t hp
    rw [(hp.2.mul hp.2).deriv]
    nlinarith [mul_nonneg hp.1 (sq_nonneg (f t))]
  rw [he, integral_const_mul] at hh
  linarith

/-- The factor generator only has to damp each real component.
The integrability of the pairing is joint in frequency and time. -/
theorem spectral_dissipation {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {T : ℝ} (ht : 0 ≤ T) {L : Ω → ℝ} {f g b : Ω → ℝ → ℝ}
    (hi : Integrable (fun z : Ω × ℝ => f z.1 z.2 * g z.1 z.2)
      (ν.prod (volume.restrict (Ioc 0 T))))
    (h : ∀ᵐ ξ ∂ν, 0 < L ξ ∧ AbsolutelyContinuousOnInterval (f ξ) 0 T ∧ f ξ 0 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ b ξ t ∧
        HasDerivAt (f ξ) (-(L ξ * g ξ t + b ξ t * f ξ t) / 2) t) :
    (∫ ξ, (∫ t in Ioc 0 T, f ξ t * g ξ t) ∂ν) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [h, hi.prod_right_ae] with ξ hξ hiξ
  obtain ⟨hl,ha,hz,hb⟩ := hξ
  have hs := scalar_dissipation ht ha hz (g := g ξ) (b := b ξ) hiξ hb
  exact nonpos_of_mul_nonpos_right (by linarith [sq_nonneg (f ξ T)] :
    L ξ * (∫ t in Ioc 0 T, f ξ t * g ξ t) ≤ 0) hl

/-- Pass from nonpositive pairing to the energy inequality with constant one. -/
theorem energy_of_pairing {X : Type*} [MeasurableSpace X] {m : Measure X}
    {u j : X → ℂ}
    (hu : Integrable (fun x => ‖u x‖ * ‖u x‖) m)
    (hj : Integrable (fun x => inner ℝ (u x) (j x)) m)
    (he : Integrable (fun x => ‖j x - u x‖ * ‖u x‖) m)
    (hn : (∫ x, inner ℝ (u x) (j x) ∂m) ≤ 0) :
    (∫ x, ‖u x‖ * ‖u x‖ ∂m) ≤ ∫ x, ‖j x - u x‖ * ‖u x‖ ∂m := by
  have hh : (∫ x, ‖u x‖ * ‖u x‖ ∂m) ≤
      ∫ x, inner ℝ (u x) (j x) + ‖j x - u x‖ * ‖u x‖ ∂m := by
    refine integral_mono hu (hj.add he) (fun x => ?_)
    have h := abs_real_inner_le_norm (u x) (u x - j x)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev] at h
    linarith [(le_abs_self _).trans h]
  rw [integral_add hj he] at hh
  linarith

/-- Input to the mode estimate. The two components can be encoded in Ω.
The last equality is the real Plancherel pairing in the price variable. -/
structure SpectralWitness {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (m : Measure X) (ν : Measure Ω) (T : ℝ) (u j : X → ℂ) where
  f : Ω → ℝ → ℝ
  g : Ω → ℝ → ℝ
  b : Ω → ℝ → ℝ
  L : Ω → ℝ
  finite : Integrable (fun z : Ω × ℝ => f z.1 z.2 * g z.1 z.2)
    (ν.prod (volume.restrict (Ioc 0 T)))
  evolution : ∀ᵐ ξ ∂ν, 0 < L ξ ∧ AbsolutelyContinuousOnInterval (f ξ) 0 T ∧ f ξ 0 = 0 ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ b ξ t ∧
      HasDerivAt (f ξ) (-(L ξ * g ξ t + b ξ t * f ξ t) / 2) t
  pairing : (∫ x, inner ℝ (u x) (j x) ∂m) = ∫ ξ, (∫ t in Ioc 0 T, f ξ t * g ξ t) ∂ν

theorem SpectralWitness.energy {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {m : Measure X} {ν : Measure Ω} [SFinite ν] {T : ℝ} {u j : X → ℂ}
    (h : SpectralWitness m ν T u j) (ht : 0 ≤ T)
    (hu : Integrable (fun x => ‖u x‖ * ‖u x‖) m)
    (hj : Integrable (fun x => inner ℝ (u x) (j x)) m)
    (he : Integrable (fun x => ‖j x - u x‖ * ‖u x‖) m) :
    (∫ x, ‖u x‖ * ‖u x‖ ∂m) ≤ ∫ x, ‖j x - u x‖ * ‖u x‖ ∂m := by
  apply energy_of_pairing hu hj he
  rw [h.pairing]
  exact spectral_dissipation ht h.finite h.evolution

/-- No energy inequality is assumed here. The data are the scalar mode
evolutions and the pairing identity, with integrability on both sides. -/
theorem law_eq_of_spectral_evolution {X Ω ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [Fintype ι]
    {m : Measure X} [IsFiniteMeasure m] {ν : Measure Ω} [SFinite ν]
    {w ω : ι → ℝ} {T : ℝ} (ht : 0 ≤ T) (p q : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (p x)] [∀ x, IsProbabilityMeasure (q x)]
    (hw : ∀ i, 0 ≤ w i) (small : 3*(∑ i, w i) < 1 - ∑ i, w i)
    (hm : ∀ k, AEStronglyMeasurable (fun x => gap (p x) (q x) k) m)
    (V : X → ℝ → ℝ) (c : X → ι → ℂ)
    (hV : ∀ x, Measurable (V x)) (hp : ∀ x y, 0 < V x y)
    (hi : ∀ x, Integrable (V x) (p x)) (hj : ∀ x, Integrable (V x) (q x))
    (hc : ∀ x i, ‖c x i‖ ≤ w i)
    (rep : ∀ x (y : ℝ), (V x y : ℂ) =
      1 + ∑ i, c x i * Complex.exp (ω i * (y : ℂ) * Complex.I))
    (modes : ∀ k : ℝ,
      let u := fun x => charFun (p x) k - charFun (q x) k
      let j := fun x => charFun (tilted (V x) (p x)) k - charFun (tilted (V x) (q x)) k
      Integrable (fun x => ‖u x‖ * ‖u x‖) m ∧
      Integrable (fun x => inner ℝ (u x) (j x)) m ∧
      Integrable (fun x => ‖j x - u x‖ * ‖u x‖) m ∧
      Nonempty (SpectralWitness m ν T u j)) : p =ᵐ[m] q := by
  refine law_eq_of_tilted_energy (ω := ω) p q (C := 1) zero_le_one hw
    (by simpa using small) hm V c hV hp hi hj hc rep ?_
  intro k
  obtain ⟨hu,hj',he,⟨hs⟩⟩ := modes k
  refine ⟨he,?_⟩
  rw [one_mul]
  exact hs.energy ht hu hj' he

end LSV.Calibration.Comparison.Frequency
