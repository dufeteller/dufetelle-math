/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SectionSobolevAmplitude
import LSV.StrongExistence.MaximalPriceBracketBudget

/-! The positive-time price bracket bound from mixed Sobolev regularity. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace LSV

/-- On a compact price range and a compact localization of the factor,
mixed Sobolev regularity gives an integrable bracket-gap bound. Only
the price used to evaluate the one-sided maximal function needs its
marginal density here. -/
theorem exists_integrable_price_bracket_budget_of_sobolev
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν]
    (X Y : ℝ → Ω → ℝ) (hX : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (F D : ℝ × ℝ → ℝ) (hF : Measurable F) (hD : Measurable D)
    {R p C L : ℝ} (hR : 0 ≤ R) (hp : 1 < p) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hMarg : ∀ᵐ t ∂ν, μ.map (X t) = volume.withDensity (fun x => q (t,x)))
    (hBound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ c)
    (K₁ K₂ : ℝ × Ω → ℝ × ℝ) (active : ℝ × Ω → Prop)
    (hK : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      X w.1 w.2 ∈ Icc (-R) R ∧ Y w.1 w.2 ∈ Icc (-R) R ∧
      ‖K₁ w‖ ≤ C ∧ ‖K₂ w‖ ≤ C ∧ ‖K₁ w - K₂ w‖ ≤ L * |X w.1 w.2 - Y w.1 w.2|) :
    let J := Icc (-R - 1) (R + 1)
    (∀ᵐ t ∂ν, ∀ x ∈ J, ∀ y ∈ J,
      IntervalIntegrable (fun z => D (t,z)) volume x y ∧
      F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) →
    (∫⁻ t, ((1 + ∫⁻ y in J,
      ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ∞ →
    ∃ G : ℝ × Ω → ℝ, Integrable G (ν.prod μ) ∧
      ∀ᵐ w : ℝ × Ω ∂ν.prod μ, 0 ≤ G w ∧ (active w →
        let x := X w.1 w.2
        let y := Y w.1 w.2
        let σ₁ := F (w.1,x) • K₁ w
        let σ₂ := F (w.1,y) • K₂ w
        (σ₁.1 - σ₂.1)^2 + (σ₁.2 - σ₂.2)^2 ≤ |Real.exp x - Real.exp y| * G w) := by
  intro J hFTC hEnergy
  have hJ' : -R - 1 < R + 1 := by linarith
  obtain ⟨A, hA, hA₀, hA₂, hAmp⟩ :=
    exists_square_integrable_section_amplitude ν hJ' hp F D hF hD hFTC hEnergy
  let Q := Icc (-R) R
  let D₀ := (Prod.snd ⁻¹' J).indicator D
  let f := fun w => ENNReal.ofReal |D₀ w| ^ p
  let e := fun t => ∫⁻ y in J, ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p
  have hJm : MeasurableSet J := measurableSet_Icc
  have hQm : MeasurableSet Q := measurableSet_Icc
  have hQJ : Q ⊆ J := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hD₀ : Measurable D₀ := hD.indicator (measurable_snd hJm)
  have hf : Measurable f := (continuous_abs.measurable.comp hD₀).ennreal_ofReal.pow_const p
  have he : Measurable e := (((continuous_abs.measurable.comp hF).ennreal_ofReal.pow_const p).add
    ((continuous_abs.measurable.comp hD).ennreal_ofReal.pow_const p)).lintegral_prod_right'
      (ν := volume.restrict J)
  have hfE (t : ℝ) : ∫⁻ y, f (t,y) ≤ e t := calc
    _ = ∫⁻ y in J, ENNReal.ofReal |D (t,y)| ^ p := by
      rw [← lintegral_indicator hJm]
      congr 1
      funext y
      by_cases hy : y ∈ J
      · simp [f, D₀, hy]
      · simp [f, D₀, hy, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
    _ ≤ _ := lintegral_mono (fun _ => le_add_self)
  have hEfin : ∀ᵐ t ∂ν, e t ≠ ∞ := by
    have hm : Measurable (fun t => ((1 + e t) ^ (1 / p)) ^ (2 : ℝ)) :=
      (((measurable_const.add he).pow_const (1 / p)).pow_const (2 : ℝ))
    filter_upwards [ae_lt_top hm (by simpa only [ENNReal.rpow_two] using hEnergy)] with t ht
    intro ht'
    change ((1 + e t) ^ (1 / p)) ^ (2 : ℝ) < ∞ at ht
    have htop : 1 + e t = ∞ := top_unique (ht' ▸ le_add_self)
    rw [htop, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.top_rpow_of_pos (by norm_num)] at ht
    exact (lt_irrefl ∞) ht
  have hfFin : ∀ᵐ t ∂ν, (∫⁻ y, f (t,y)) ≠ ∞ :=
    hEfin.mono (fun t ht => ne_top_of_le_ne_top ht (hfE t))
  have hB₂ : (∫⁻ t, ((1 + ∫⁻ y, f (t,y)) ^ (1 / p))^2 ∂ν) ≠ ∞ := by
    apply ne_top_of_le_ne_top hEnergy
    exact lintegral_mono (fun t => pow_le_pow_left'
      (ENNReal.rpow_le_rpow (add_le_add_right (hfE t) 1) (show 0 ≤ 1 / p by positivity)) 2)
  have hQfin : volume Q ≠ ∞ := by dsimp [Q]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  obtain ⟨hGi, hM⟩ := integrable_maximal_price_bracket_budget μ ν X hX q f hq hf
    A hA hA₀ Q hQm hQfin (R := R) (Rmax := 4 * R) hp hC hL c hc hMarg hBound hfFin hA₂ hB₂
  refine ⟨_, hGi, ?_⟩
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × Ω → ℝ) (ν.prod μ) ν :=
    Measure.quasiMeasurePreserving_fst
  have hFTCa := hfst.ae hFTC
  have hAmpa := hfst.ae hAmp
  filter_upwards [hFTCa, hAmpa, hK, hM] with w hFTC hAmp hK hM
  refine ⟨?_, fun ha => ?_⟩
  · have := hA₀ w.1
    positivity
  · obtain ⟨hx, hy, hk₁, hk₂, hk⟩ := hK ha
    have hxJ := hQJ hx
    have hyJ := hQJ hy
    let x := X w.1 w.2
    let y := Y w.1 w.2
    have hxy : 2 * |x - y| ≤ 4 * R := by
      have h : |x - y| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      linarith
    have heq : EqOn (fun z => D (w.1,z)) (fun z => D₀ (w.1,z)) (uIoc x y) := by
      intro z hz
      have hz' : z ∈ J := uIoc_subset_uIcc.trans (uIcc_subset_Icc hxJ hyJ) hz
      simp [D₀, hz']
    have hae : (fun z => D (w.1,z)) =ᵐ[volume.restrict (uIoc x y)] (fun z => D₀ (w.1,z)) :=
      (ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc x y))).mono heq
    have hi := (hFTC x hxJ y hyJ).1.congr_ae hae
    have hFtc := (hFTC x hxJ y hyJ).2.trans (intervalIntegral.integral_congr_ae_restrict hae)
    have h := squared_price_bracket_gap_of_maximal hp hxy hx.1 hy.1 hL (hA₀ w.1)
      (fun z => D₀ (w.1,z)) (fun z => F (w.1,z))
      (hD₀.comp (measurable_const.prodMk measurable_id)) hi hFtc
      (K₁ w) (K₂ w) hk₁ hk₂ hk (hAmp x hxJ) (hAmp y hyJ)
    have heM : Q.indicator (fun x => localBallMaximal (4 * R) (fun z => f (w.1,z)) x ^ (1 / p)) x =
        localBallMaximal (4 * R) (fun z => f (w.1,z)) x ^ (1 / p) := indicator_of_mem hx _
    dsimp only
    rw [show X w.1 w.2 = x from rfl, heM] at hM ⊢
    exact h hM

end LSV
