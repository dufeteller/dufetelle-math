/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dissipation for the stationary comparison

At fixed time and price the labels carry a flux `S` and a centered tail moment `C`.
Their integrals coincide. The identity below turns the excess in a weighted
entropy production into the integral of a square. The label measure can be any
measure, in particular the probability law of a continuum of labels.

The final theorem concerns a scalar energy on an ancient time interval. It
assumes a dissipation inequality and a small-dissipation criterion. Deriving
these hypotheses from a Fokker–Planck equation is a separate analytical step.
-/

open MeasureTheory Filter Set

namespace LSV.Calibration.Comparison

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Data at one price. No positive lower bound for `C` is required. The
support condition makes the zero convention for division compatible with
the identity, including on zero-mass portions of the label space. -/
structure StationarySection (μ : Measure Ω) (m : ℝ) (v f S C : Ω → ℝ) : Prop where
  moment_pos : 0 < m
  tail_nonneg : ∀ᵐ w ∂μ, 0 ≤ C w
  flux_zero : ∀ᵐ w ∂μ, C w = 0 → S w = 0
  balance : ∀ᵐ w ∂μ, v w * f w = m * S w
  flux_integrable : Integrable S μ
  tail_integrable : Integrable C μ
  production_integrable : Integrable (fun w => v w * f w * S w / C w) μ
  same_mass : (∫ w, S w ∂μ) = ∫ w, C w ∂μ

namespace StationarySection

variable {m : ℝ} {v f S C : Ω → ℝ} (h : StationarySection μ m v f S C)

include h

private theorem dissipation_expansion :
    (fun w => m * (S w - C w) ^ 2 / C w) =ᵐ[μ]
      (fun w => v w * f w * S w / C w - (2 * m) * S w + m * C w) := by
  filter_upwards [h.balance, h.flux_zero] with w hw hz
  rw [hw]
  by_cases hc : C w = 0
  · simp [hc, hz hc]
  · field_simp
    ring

/-- Finiteness of the weighted square follows from finiteness of the
production and of the two masses. -/
theorem integrable_dissipation :
    Integrable (fun w => m * (S w - C w) ^ 2 / C w) μ :=
  ((h.production_integrable.sub (h.flux_integrable.const_mul (2 * m))).add
    (h.tail_integrable.const_mul m)).congr h.dissipation_expansion.symm

/-- The two mass integrals cancel the linear terms in the expansion. -/
theorem integral_sub_eq_dissipation :
    (∫ w, v w * f w * S w / C w ∂μ) - (∫ w, v w * f w ∂μ) =
      ∫ w, m * (S w - C w) ^ 2 / C w ∂μ := by
  have hv : (fun w => v w * f w) =ᵐ[μ] (fun w => m * S w) := h.balance
  have hsub : Integrable (fun w => v w * f w * S w / C w - (2 * m) * S w) μ :=
    h.production_integrable.sub (h.flux_integrable.const_mul (2 * m))
  rw [integral_congr_ae hv, integral_congr_ae h.dissipation_expansion,
    integral_add hsub (h.tail_integrable.const_mul m),
    integral_sub h.production_integrable (h.flux_integrable.const_mul (2 * m)),
    integral_const_mul, integral_const_mul, integral_const_mul, h.same_mass]
  ring

private theorem dissipation_nonneg :
    0 ≤ᵐ[μ] (fun w => m * (S w - C w) ^ 2 / C w) := by
  filter_upwards [h.tail_nonneg] with w hc
  exact div_nonneg (mul_nonneg h.moment_pos.le (sq_nonneg _)) hc

/-- Production dominates the weighted mass. -/
theorem integral_le_production :
    (∫ w, v w * f w ∂μ) ≤ ∫ w, v w * f w * S w / C w ∂μ := by
  rw [← sub_nonneg, h.integral_sub_eq_dissipation]
  exact integral_nonneg_of_ae h.dissipation_nonneg

/-- Equality in the production bound is equivalent to equality of flux
and tail moment almost everywhere in the label. -/
theorem integral_eq_iff :
    (∫ w, v w * f w * S w / C w ∂μ) = (∫ w, v w * f w ∂μ) ↔ S =ᵐ[μ] C := by
  rw [← sub_eq_zero, h.integral_sub_eq_dissipation,
    integral_eq_zero_iff_of_nonneg_ae h.dissipation_nonneg h.integrable_dissipation]
  constructor
  · intro he
    filter_upwards [he, h.flux_zero] with w hw hz
    change m * (S w - C w) ^ 2 / C w = 0 at hw
    by_cases hc : C w = 0
    · exact (hz hc).trans hc.symm
    · have hnum := (div_eq_zero_iff.mp hw).resolve_right hc
      have hsq := (mul_eq_zero.mp hnum).resolve_left h.moment_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro he
    filter_upwards [he] with w hw
    simp [hw]

end StationarySection

/-- If the integrated production excess vanishes, first remove the price
integral, then recover the almost-everywhere identity in each label section.
This keeps the order of the two exceptional sets explicit. -/
theorem stationary_excess_eq_zero_iff
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {m : X → ℝ} {v : Ω → ℝ} {f S C : X → Ω → ℝ}
    (h : ∀ᵐ x ∂ν, StationarySection μ (m x) v (f x) (S x) (C x))
    (hi : Integrable (fun x =>
      (∫ w, v w * f x w * S x w / C x w ∂μ) - (∫ w, v w * f x w ∂μ)) ν) :
    (∫ x, ((∫ w, v w * f x w * S x w / C x w ∂μ) -
      (∫ w, v w * f x w ∂μ)) ∂ν) = 0 ↔ ∀ᵐ x ∂ν, S x =ᵐ[μ] C x := by
  have hn : 0 ≤ᵐ[ν] (fun x =>
      (∫ w, v w * f x w * S x w / C x w ∂μ) - (∫ w, v w * f x w ∂μ)) := by
    filter_upwards [h] with x hx
    exact sub_nonneg.mpr hx.integral_le_production
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro he
    filter_upwards [h, he] with x hx heq
    exact hx.integral_eq_iff.mp (sub_eq_zero.mp heq)
  · intro he
    filter_upwards [h, he] with x hx heq
    exact sub_eq_zero.mpr (hx.integral_eq_iff.mpr heq)

/-- An abstract Liouville reduction on negative times.

The energy lies in `[a, b]` at all regular times, a set of full measure.
Its decrease between regular times pays for the integral of a nonnegative
dissipation. If arbitrarily small dissipation forces the energy close to
`a`, the energy is minimal at every regular time and dissipation vanishes
almost everywhere in its past. No time continuity of either function is
assumed. -/
theorem ancient_dissipation_rigidity
    {E D : ℝ → ℝ} {a b : ℝ} {regular : ℝ → Prop}
    (hreg : ∀ᵐ t : ℝ, t ≤ 0 → regular t)
    (hb : ∀ t ≤ 0, regular t → a ≤ E t ∧ E t ≤ b)
    (hD : ∀ᵐ t : ℝ, t ≤ 0 → 0 ≤ D t)
    (hdec : ∀ s t : ℝ, s ≤ t → t ≤ 0 → regular s → regular t →
      IntegrableOn D (Ioc s t) ∧ 2 * E t + (∫ r in Ioc s t, D r) ≤ 2 * E s)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ≤ 0, regular t → D t < δ → E t ≤ a + ε) :
    ∀ t ≤ 0, regular t → E t = a ∧ (∀ᵐ r ∂volume.restrict (Iic t), D r = 0) := by
  have earlier : ∀ z : ℝ, z ≤ 0 → ∃ s ≤ z, regular s := by
    intro z hz
    have hpos : volume (Ioc (z - 1) z) ≠ 0 := by
      rw [Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff]
      linarith
    obtain ⟨s, hs, hgs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (ae_restrict_of_ae hreg)
    exact ⟨s, hs.2, hgs (hs.2.trans hz)⟩
  have hnn : ∀ s t : ℝ, t ≤ 0 → 0 ≤ᵐ[volume.restrict (Ioc s t)] D := by
    intro s t ht
    filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Ioc] with r hr hst
    exact hr (hst.2.trans ht)
  have antitone : ∀ s t : ℝ, s ≤ t → t ≤ 0 → regular s → regular t → E t ≤ E s := by
    intro s t hst ht hgs hgt
    have h := (hdec s t hst ht hgs hgt).2
    have hpos := integral_nonneg_of_ae (hnn s t ht)
    linarith
  have minimal : ∀ t ≤ 0, regular t → E t = a := by
    intro t ht hgt
    obtain ⟨hlo, hhi⟩ := hb t ht hgt
    refine le_antisymm ?_ hlo
    by_contra! hgap
    obtain ⟨δ, hd, hcrit⟩ := hsmall ((E t - a) / 2) (by linarith)
    let L := (2 * (b - E t) + 1) / δ
    have hL : 0 < L := div_pos (by linarith) hd
    obtain ⟨s, hs, hgs⟩ := earlier (t - L) (by linarith)
    have hst : s ≤ t := by linarith
    obtain ⟨hi, hcost⟩ := hdec s t hst ht hgs hgt
    have hlower : (fun _ => δ) ≤ᵐ[volume.restrict (Ioc s t)] D := by
      filter_upwards [ae_restrict_of_ae hreg, ae_restrict_mem measurableSet_Ioc] with r hg hr
      have hr0 := hr.2.trans ht
      have hmono := antitone r t hr.2 ht (hg hr0) hgt
      apply le_of_not_gt
      intro hlt
      have hclose := hcrit r hr0 (hg hr0) hlt
      linarith
    have hic : IntegrableOn (fun _ => δ) (Ioc s t) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hpay := integral_mono_ae hic hi hlower
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul] at hpay
    have hlong := mul_le_mul_of_nonneg_right (show L ≤ t - s by linarith) hd.le
    have hprod : L * δ = 2 * (b - E t) + 1 := div_mul_cancel₀ _ hd.ne'
    linarith [(hb s (hst.trans ht) hgs).2]
  intro t ht hgt
  refine ⟨minimal t ht hgt, (ae_restrict_iff' measurableSet_Iic).mpr ?_⟩
  have hall : ∀ᵐ r : ℝ, ∀ n : ℕ, t - n < r → r ≤ t → D r = 0 := by
    rw [ae_all_iff]
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    obtain ⟨s, hs, hgs⟩ := earlier (t - n) (by linarith)
    have hst : s ≤ t := by linarith
    obtain ⟨hi, hcost⟩ := hdec s t hst ht hgs hgt
    have hzero : (∫ r in Ioc s t, D r) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae (hnn s t ht))
      linarith [minimal s (hst.trans ht) hgs, minimal t ht hgt]
    have hz : ∀ᵐ r ∂volume.restrict (Ioc s t), D r = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hnn s t ht) hi).mp hzero
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hz] with r hr
    exact fun hnr hrt => hr ⟨hs.trans_lt hnr, hrt⟩
  filter_upwards [hall] with r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
  exact hr n (by linarith)

end LSV.Calibration.Comparison
