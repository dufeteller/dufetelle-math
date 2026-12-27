/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalWeakMoment
import LSV.StrongExistence.ConditionalFibreBudgets
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity

/-! Lemma 15.3 for normalized conditional fibres and the selected moment limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Uniform inverse-root bounds rule out a zero limit on a positive
measure set. The extended inverse takes the value infinity at zero. -/
private theorem positive_limit_of_inverse_budget
    {E : Type*} [MeasurableSpace E] (ν : Measure E) {a b s : ℝ} (hs : 0 < s)
    (M : ℕ → E × ℝ → ℝ) (Mlim : E × ℝ → ℝ)
    (hM : ∀ j, Measurable (M j)) (hMlim : Measurable Mlim)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hpos : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M j (t,x))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => M j (t,x)) atTop (𝓝 (Mlim (t,x))))
    (hB : ∀ j, ∀ᵐ t ∂ν, (∫⁻ x in Ioc a b,
      ENNReal.ofReal |(Real.sqrt (M j (t,x)))⁻¹| ^ s) ≤ C) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < Mlim (t,x) := by
  let ξ := volume.restrict (Ioc a b)
  have he : ξ = volume.restrict (Icc a b) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [← he] at hpos hlim ⊢
  filter_upwards [hpos,hlim,ae_all_iff.2 hB] with t hp hl hb
  let A (m : ℝ) := (ENNReal.ofReal (Real.sqrt m))⁻¹ ^ s
  have hA : Continuous A :=
    ENNReal.continuous_rpow_const.comp ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).fun_inv)
  have hm (j : ℕ) : Measurable (fun x => A (M j (t,x))) :=
    hA.measurable.comp ((hM j).comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun x => A (Mlim (t,x))) :=
    hA.measurable.comp (hMlim.comp (measurable_const.prodMk measurable_id))
  have hAj (j : ℕ) : (∫⁻ x, A (M j (t,x)) ∂ξ) ≤ C := by
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (hb j)
    filter_upwards [hp j] with x hx
    dsimp [A]
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx)),
      ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr hx)]
  have hInt : (∫⁻ x, A (Mlim (t,x)) ∂ξ) ≤ C := by
    calc
      _ = ∫⁻ x, liminf (fun j => A (M j (t,x))) atTop ∂ξ := lintegral_congr_ae
        (hl.mono (fun _ hx => ((hA.tendsto _).comp hx).liminf_eq.symm))
      _ ≤ liminf (fun j => ∫⁻ x, A (M j (t,x)) ∂ξ) atTop := lintegral_liminf_le hm
      _ ≤ C := liminf_le_of_frequently_le' (.of_forall hAj)
  filter_upwards [ae_lt_top hm' (hInt.trans_lt hC.lt_top).ne] with x hx
  by_contra! h
  have hx' : A (Mlim (t,x)) = ⊤ := by simp [A,Real.sqrt_eq_zero_of_nonpos h, hs]
  exact (ne_of_lt hx) hx'

/-- The regularity of the inverse square root on one compact price strip. -/
def ReciprocalConditionalMomentRegularity {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (a b s : ℝ) (M : E × ℝ → ℝ) : Prop :=
  let ξ := volume.restrict (Ioc a b)
  ∃ (F G : E × ℝ → ℝ) (C : ℝ≥0∞), Measurable F ∧ Measurable G ∧ C < ⊤ ∧
    (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) a b ∧
      (fun x => (Real.sqrt (M (t,x)))⁻¹) =ᵐ[volume.restrict (Icc a b)] (fun x => F (t,x)) ∧
      (fun x => G (t,x)) =ᵐ[ξ] deriv (fun x => F (t,x))) ∧
    (∀ᵐ t ∂ν, (∫⁻ x, ENNReal.ofReal |F (t,x)| ^ s ∂ξ) ≤ C) ∧
    (∫⁻ t, (∫⁻ x, ENNReal.ofReal |G (t,x)| ^ s ∂ξ) ^ (2/s) ∂ν) < ⊤

/-- Closure on the selected sequence, with positivity of the limit
deduced from the same marginal minorant and inverse moment budget. -/
theorem conditional_moment_sobolev_of_centred_fibre_bounds
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {l a b r β : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r) (hβ : 1 < β)
    (M m n : ℕ → E × ℝ → ℝ) (Mlim : E × ℝ → ℝ)
    (hM : ∀ j, Measurable (M j)) (hm : ∀ j, Measurable (m j)) (hn : ∀ j, Measurable (n j))
    (hMlim : Measurable Mlim)
    (hweak : ∀ᵐ t ∂ν, ∀ j, HasWeakScalarDerivativeOnInterval (fun x => M j (t,x))
      (fun x => M j (t,x) * (m j (t,x) + n j (t,x))) l r)
    (hpos : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M j (t,x))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => M j (t,x)) atTop (𝓝 (Mlim (t,x))))
    (q D N P : ℕ → E × ℝ → ℝ≥0∞)
    (hq : ∀ j, Measurable (q j)) (hD : ∀ j, Measurable (D j))
    (hN : ∀ j, Measurable (N j)) (hP : ∀ j, Measurable (P j))
    (c CD CN CP : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ⊤)
    (hCD : CD ≠ ⊤) (hCN : CN ≠ ⊤) (hCP : CP ≠ ⊤)
    (hc : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ q j (t,x)) :
    let ξ := volume.restrict (Ioc a b)
    let Q := fun j t => ξ.withDensity (fun x => q j (t,x))
    (∀ j, ∀ᵐ t ∂ν, Q j t univ ≤ 1) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      ENNReal.ofReal |m j (t,x) / Real.sqrt (M j (t,x))| ≤
        D j (t,x) ^ (1 / 2 : ℝ) * N j (t,x) ^ (1 / 2 : ℝ)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |n j (t,x) / Real.sqrt (M j (t,x))|)^2 ≤ P j (t,x)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |(Real.sqrt (M j (t,x)))⁻¹|)^2 ≤ N j (t,x)) →
    (∀ j, (∫⁻ t, (∫⁻ x, D j (t,x) ∂Q j t) ∂ν) ≤ CD) →
    (∀ j, ∀ᵐ t ∂ν, (∫⁻ x, N j (t,x)^β ∂Q j t) ≤ CN) →
    (∀ j, (∫⁻ t, (∫⁻ x, P j (t,x) ∂Q j t) ∂ν) ≤ CP) →
    ReciprocalConditionalMomentRegularity ν a b (2*β/(1+β)) Mlim := by
  intro ξ Q hmass hmD hnP hFamp hCDt hCNt hCPt
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hC : c⁻¹*(1+CN) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc₀) (ENNReal.add_ne_top.mpr ⟨by simp,hCN⟩)
  have hposlim := positive_limit_of_inverse_budget ν (by positivity : 0 < 2*β/(1+β)) M Mlim
    hM hMlim _ hC hpos hlim (fun j => ?_)
  · obtain ⟨F,G,hF,hG,hsec,hA,hE⟩ := conditional_moment_sobolev_of_local_fibre_bounds ν hla hab hbr
      hβ M m n Mlim hM hm hn hMlim hweak hpos hposlim hlim q D N P hq hD hN hP
      c CD CN CP hc₀ hcfin hCD hCN hCP hc hmass hmD hnP hFamp hCDt hCNt hCPt
    exact ⟨F,G,_,hF,hG,hC.lt_top,hsec,hA,hE⟩
  · filter_upwards [hc j,hmass j,hFamp j,hCNt j] with t h₁ h₂ h₃ h₄
    have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
    exact reciprocal_moment_spatial_amplitude_budget ξ (fun x => q j (t,x))
      (fun x => ENNReal.ofReal |(Real.sqrt (M j (t,x)))⁻¹|) (fun x => N j (t,x))
      ((hq j).comp hmap)
      (continuous_abs.measurable.comp (((hM j).comp hmap).sqrt.inv)).ennreal_ofReal
      c hc₀ hcfin h₁ β hβ CN h₂ h₃ h₄

/-- Conditional density fibres in (12.3)–(12.4), expressed as probability
kernels. The price marginal is integrated separately. -/
structure CenteredConditionalFibres (E Y : Type*) [MeasurableSpace E] [MeasurableSpace Y] where
  conditionalLaw : Kernel (E × ℝ) Y
  probability : IsMarkovKernel conditionalLaw
  variance : (E × ℝ) × Y → ℝ
  score : (E × ℝ) × Y → ℝ
  priceLogDerivative : (E × ℝ) × Y → ℝ
  variance_measurable : Measurable variance
  score_measurable : Measurable score
  priceLogDerivative_measurable : Measurable priceLogDerivative

namespace CenteredConditionalFibres

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
variable (U : CenteredConditionalFibres E Y)

noncomputable def moment (w : E × ℝ) : ℝ :=
  ∫ y, U.variance (w,y) ∂U.conditionalLaw w

noncomputable def centeredMean (w : E × ℝ) : ℝ :=
  ∫ y, (U.variance (w,y) / U.moment w)*U.score (w,y) ∂U.conditionalLaw w

noncomputable def priceMean (w : E × ℝ) : ℝ :=
  (∫ y, U.variance (w,y)*U.priceLogDerivative (w,y) ∂U.conditionalLaw w) / U.moment w

noncomputable def centeredEnergy (w : E × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((U.variance (w,y) / U.moment w) *
    (U.score (w,y) - U.centeredMean w)^2) ∂U.conditionalLaw w

noncomputable def priceEnergy (w : E × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (U.variance (w,y) * (U.priceLogDerivative (w,y))^2 /
    (U.moment w)^2) ∂U.conditionalLaw w

noncomputable def inverseMoment (β : ℝ) (w : E × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((U.variance (w,y))⁻¹)^β ∂U.conditionalLaw w

theorem moment_measurable : Measurable U.moment := by
  let := U.probability
  exact (U.variance_measurable.stronglyMeasurable.integral_kernel_prod_right'
    (κ := U.conditionalLaw)).measurable

theorem centeredMean_measurable : Measurable U.centeredMean := by
  let := U.probability
  exact (((U.variance_measurable.div (U.moment_measurable.comp measurable_fst)).mul
    U.score_measurable).stronglyMeasurable.integral_kernel_prod_right' (κ := U.conditionalLaw)).measurable

theorem priceMean_measurable : Measurable U.priceMean := by
  let := U.probability
  have h := (U.variance_measurable.mul U.priceLogDerivative_measurable).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := U.conditionalLaw)).measurable.div U.moment_measurable

theorem centeredEnergy_measurable : Measurable U.centeredEnergy := by
  let := U.probability
  have h := (U.variance_measurable.div (U.moment_measurable.comp measurable_fst)).mul
    ((U.score_measurable.sub (U.centeredMean_measurable.comp measurable_fst)).pow_const 2)
  exact h.ennreal_ofReal.lintegral_kernel_prod_right' (κ := U.conditionalLaw)

theorem priceEnergy_measurable : Measurable U.priceEnergy := by
  let := U.probability
  have h := (U.variance_measurable.mul (U.priceLogDerivative_measurable.pow_const 2)).div
    ((U.moment_measurable.comp measurable_fst).pow_const 2)
  exact h.ennreal_ofReal.lintegral_kernel_prod_right' (κ := U.conditionalLaw)

theorem inverseMoment_measurable (β : ℝ) : Measurable (U.inverseMoment β) := by
  let := U.probability
  exact (U.variance_measurable.inv.ennreal_ofReal.pow_const β).lintegral_kernel_prod_right'
    (κ := U.conditionalLaw)

/-- Finiteness of the signed terms in the weak centering identities. -/
def HasCenteringAt (w : E × ℝ) : Prop :=
  let u := U.conditionalLaw w
  (∀ᵐ y ∂u, 0 < U.variance (w,y)) ∧
  Integrable (fun y => U.variance (w,y)) u ∧
  Integrable (fun y => U.score (w,y)) u ∧ (∫ y, U.score (w,y) ∂u) = 0 ∧
  Integrable (fun y => U.variance (w,y) * U.score (w,y)) u ∧
  Integrable (fun y => U.variance (w,y) * U.priceLogDerivative (w,y)) u

theorem HasCenteringAt.moment_pos {U : CenteredConditionalFibres E Y} {w : E × ℝ}
    (h : U.HasCenteringAt w) : 0 < U.moment w := by
  let := U.probability
  exact probability_positive_mean _ h.2.1 h.1

private theorem estimates_at (w : E × ℝ) {β : ℝ} (hβ : 1 < β) (h : U.HasCenteringAt w)
    (hD : U.centeredEnergy w < ⊤) (hN : U.inverseMoment β w < ⊤) (hP : U.priceEnergy w < ⊤) :
    let M := U.moment w
    let N := U.inverseMoment 1 w
    ENNReal.ofReal |U.centeredMean w / Real.sqrt M| ≤
      (U.centeredEnergy w)^(1/2 : ℝ) * N^(1/2 : ℝ) ∧
    (ENNReal.ofReal |U.priceMean w / Real.sqrt M|)^2 ≤ U.priceEnergy w ∧
    (ENNReal.ofReal |(Real.sqrt M)⁻¹|)^2 ≤ N ∧
    N^β ≤ U.inverseMoment β w := by
  intro M N
  let := U.probability
  let u := U.conditionalLaw w
  let V := fun y => U.variance (w,y)
  let f := fun y => U.score (w,y)
  let L := fun y => U.priceLogDerivative (w,y)
  let D := fun y => (V y / M) * (f y - U.centeredMean w)^2
  let P := fun y => V y * (L y)^2 / M^2
  obtain ⟨hV,hiV,hif,hf₀,hiVf,hiVL⟩ := h
  have hM : 0 < M := probability_positive_mean V hiV hV
  have hmap : Measurable (fun y : Y => (w,y)) := measurable_const.prodMk measurable_id
  have hVm := U.variance_measurable.comp hmap
  have hfm := U.score_measurable.comp hmap
  have hLm := U.priceLogDerivative_measurable.comp hmap
  have hD₀ : ∀ᵐ y ∂u, 0 ≤ D y :=
    hV.mono (fun _ hy => mul_nonneg (div_nonneg hy.le hM.le) (sq_nonneg _))
  have hP₀ : ∀ᵐ y ∂u, 0 ≤ P y :=
    hV.mono (fun _ hy => div_nonneg (mul_nonneg hy.le (sq_nonneg _)) (sq_nonneg _))
  have hiD : Integrable D u :=
    ⟨(((hVm.div_const M).mul ((hfm.sub_const (U.centeredMean w)).pow_const 2)).aestronglyMeasurable),
      (hasFiniteIntegral_iff_ofReal hD₀).2 hD⟩
  have hiP : Integrable P u :=
    ⟨(((hVm.mul (hLm.pow_const 2)).div_const (M^2)).aestronglyMeasurable),
      (hasFiniteIntegral_iff_ofReal hP₀).2 hP⟩
  have hiP' : Integrable (fun y => V y*(L y)^2) u :=
    (hiP.mul_const (M^2)).congr (ae_of_all _ (fun y => by
      change V y*(L y)^2 / M^2 * M^2 = _
      exact div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')))
  have heN : U.inverseMoment β w = ∫⁻ y, ENNReal.ofReal (((V y)⁻¹)^β) ∂u :=
    lintegral_congr_ae (hV.mono (fun _ hy => ENNReal.ofReal_rpow_of_nonneg
      (inv_nonneg.mpr hy.le) (zero_lt_one.trans hβ).le))
  have hiNβ : Integrable (fun y => ((V y)⁻¹)^β) u :=
    ⟨(hVm.inv.pow_const β).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (hV.mono (fun _ hy => Real.rpow_nonneg (inv_nonneg.mpr hy.le) _))).2 (heN ▸ hN)⟩
  have hiN : Integrable (fun y => (V y)⁻¹) u := by
    refine ((integrable_const 1).add hiNβ).mono' hVm.inv.aestronglyMeasurable ?_
    filter_upwards [hV] with y hy
    have hz : 0 ≤ (V y)⁻¹ := inv_nonneg.mpr hy.le
    rw [Real.norm_of_nonneg hz]
    rcases le_total (V y)⁻¹ 1 with hle | hge
    · exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg hz _))
    · have hle := Real.rpow_le_rpow_of_exponent_le hge hβ.le
      rw [Real.rpow_one] at hle
      exact hle.trans (le_add_of_nonneg_left zero_le_one)
  have heInv : ENNReal.ofReal (∫ y, (V y)⁻¹ ∂u) = N := by
    rw [ofReal_integral_eq_lintegral_ofReal hiN (hV.mono (fun _ hy => inv_nonneg.mpr hy.le))]
    change _ = ∫⁻ y, ENNReal.ofReal (V y)⁻¹ ^ (1 : ℝ) ∂u
    simp only [ENNReal.rpow_one]
  have heD : ENNReal.ofReal (∫ y, D y ∂u) = U.centeredEnergy w :=
    ofReal_integral_eq_lintegral_ofReal hiD hD₀
  have heP : ENNReal.ofReal ((∫ y, V y*(L y)^2 ∂u)/M^2) = U.priceEnergy w := by
    rw [← integral_div]
    exact ofReal_integral_eq_lintegral_ofReal hiP hP₀
  have hN₀ : 0 ≤ ∫ y, (V y)⁻¹ ∂u := integral_nonneg_of_ae (hV.mono (fun _ hy => inv_nonneg.mpr hy.le))
  have hcent := ofReal_abs_le_rpow_half_product hN₀ (integral_nonneg_of_ae hD₀)
    (reciprocal_moment_centered_fibre u V f hV hiV hiN hif hf₀ hiVf hiD)
  rw [heInv,heD,mul_comm] at hcent
  refine ⟨hcent,?_,?_,?_⟩
  · rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← heP]
    exact ENNReal.ofReal_le_ofReal (reciprocal_moment_log_derivative_fibre u V L hV hiV hiVL hiP')
  · rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,← heInv]
    exact ENNReal.ofReal_le_ofReal (reciprocal_moment_amplitude_fibre u V hV hiV hiN)
  · rw [← heInv,ENNReal.ofReal_rpow_of_nonneg hN₀ (zero_lt_one.trans hβ).le,heN,
      ← ofReal_integral_eq_lintegral_ofReal hiNβ (hV.mono
        (fun _ hy => Real.rpow_nonneg (inv_nonneg.mpr hy.le) _))]
    exact ENNReal.ofReal_le_ofReal (probability_mean_power_le (fun y => (V y)⁻¹) β hβ.le
      (hV.mono (fun _ hy => inv_nonneg.mpr hy.le)) hiN hiNβ)

end CenteredConditionalFibres

/-- Lemma 15.3 on a compact strip. The conditional kernel represents the
normalized density of the same approximation whose scalar marginal is
`q`. All energies use this pairing. The convergence premise concerns
the already selected sequence of conditional moments. -/
theorem conditional_moment_sobolev_of_centered_energies
    {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    (ν : Measure E) [SFinite ν] {l a b r β : ℝ}
    (hla : l < a) (hab : a < b) (hbr : b < r) (hβ : 1 < β)
    (U : ℕ → CenteredConditionalFibres E Y)
    (q : ℕ → E × ℝ → ℝ≥0∞) (hq : ∀ j, Measurable (q j))
    (M : E × ℝ → ℝ) (hM : Measurable M)
    (hWeak : ∀ᵐ t ∂ν, ∀ j,
      HasWeakScalarDerivativeOnInterval (fun x => (U j).moment (t,x))
        (fun x => (U j).moment (t,x) * ((U j).centeredMean (t,x) + (U j).priceMean (t,x))) l r)
    (hCenter : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), (U j).HasCenteringAt (t,x))
    (hConv : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => (U j).moment (t,x)) atTop (𝓝 (M (t,x))))
    (c CD CN CP : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ⊤)
    (hCD : CD ≠ ⊤) (hCN : CN ≠ ⊤) (hCP : CP ≠ ⊤)
    (hc : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ q j (t,x)) :
    let Q := fun j t => (volume.restrict (Ioc a b)).withDensity (fun x => q j (t,x))
    (∀ j, ∀ᵐ t ∂ν, Q j t univ ≤ 1) →
    (∀ j, (∫⁻ t, (∫⁻ x, (U j).centeredEnergy (t,x) ∂Q j t) ∂ν) ≤ CD) →
    (∀ j, ∀ᵐ t ∂ν, (∫⁻ x, (U j).inverseMoment β (t,x) ∂Q j t) ≤ CN) →
    (∀ j, (∫⁻ t, (∫⁻ x, (U j).priceEnergy (t,x) ∂Q j t) ∂ν) ≤ CP) →
    ReciprocalConditionalMomentRegularity ν a b (2*β/(1+β)) M := by
  intro Q hMass hD hN hP
  let ξ := volume.restrict (Ioc a b)
  have he : ξ = volume.restrict (Icc a b) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hp : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < (U j).moment (t,x) := by
    rw [← he]
    filter_upwards [ae_all_iff.2 hCenter] with t ht j
    exact (ht j).mono (fun _ hx => hx.moment_pos)
  have hmap (t : E) : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
  have hm (j : ℕ) (g : E × ℝ → ℝ≥0∞) (hg : Measurable g) :
      Measurable (fun t => ∫⁻ x, g (t,x) ∂Q j t) := by
    have H (t : E) : (∫⁻ x, g (t,x) ∂Q j t) = ∫⁻ x, (q j * g) (t,x) ∂ξ :=
      lintegral_withDensity_eq_lintegral_mul ξ ((hq j).comp (hmap t)) (hg.comp (hmap t))
    simp_rw [H]
    exact ((hq j).mul hg).lintegral_prod_right'
  have hfD (j : ℕ) := ae_lt_top (hm j _ (U j).centeredEnergy_measurable) ((hD j).trans_lt hCD.lt_top).ne
  have hfP (j : ℕ) := ae_lt_top (hm j _ (U j).priceEnergy_measurable) ((hP j).trans_lt hCP.lt_top).ne
  have hF (j : ℕ) : ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      let w := (t,x)
      let V := U j
      let F := (Real.sqrt (V.moment w))⁻¹
      let N := V.inverseMoment 1 w
      ENNReal.ofReal |V.centeredMean w / Real.sqrt (V.moment w)| ≤
        (V.centeredEnergy w)^(1/2 : ℝ) * N^(1/2 : ℝ) ∧
      (ENNReal.ofReal |V.priceMean w / Real.sqrt (V.moment w)|)^2 ≤ V.priceEnergy w ∧
      (ENNReal.ofReal |F|)^2 ≤ N ∧ N^β ≤ V.inverseMoment β w := by
    filter_upwards [hCenter j,hfD j,hN j,hfP j] with t hC hDt hNt hPt
    have hC' : ∀ᵐ x ∂Q j t, (U j).HasCenteringAt (t,x) :=
      (withDensity_absolutelyContinuous ξ _).ae_le hC
    filter_upwards [hC',
      ae_lt_top ((U j).centeredEnergy_measurable.comp (hmap t)) hDt.ne,
      ae_lt_top (((U j).inverseMoment_measurable β).comp (hmap t)) (hNt.trans_lt hCN.lt_top).ne,
      ae_lt_top ((U j).priceEnergy_measurable.comp (hmap t)) hPt.ne] with x hx hxe hxn hxp
    exact (U j).estimates_at (t,x) hβ hx hxe hxn hxp
  apply conditional_moment_sobolev_of_centred_fibre_bounds ν hla hab hbr hβ
    (fun j => (U j).moment) (fun j => (U j).centeredMean) (fun j => (U j).priceMean) M
    (fun j => (U j).moment_measurable) (fun j => (U j).centeredMean_measurable)
    (fun j => (U j).priceMean_measurable) hM hWeak hp hConv q
    (fun j => (U j).centeredEnergy) (fun j => (U j).inverseMoment 1) (fun j => (U j).priceEnergy)
    hq (fun j => (U j).centeredEnergy_measurable) (fun j => (U j).inverseMoment_measurable 1)
    (fun j => (U j).priceEnergy_measurable) c CD CN CP hc₀ hcfin hCD hCN hCP hc hMass
  · exact fun j => (hF j).mono (fun _ ht => ht.mono (fun _ hx => hx.1))
  · exact fun j => (hF j).mono (fun _ ht => ht.mono (fun _ hx => hx.2.1))
  · exact fun j => (hF j).mono (fun _ ht => ht.mono (fun _ hx => hx.2.2.1))
  · exact hD
  · intro j
    filter_upwards [hF j,hN j] with t ht hNt
    exact (lintegral_mono_ae (ht.mono (fun _ hx => hx.2.2.2))).trans hNt
  · exact hP

/-- The limiting density can supply the centering and energy bounds
directly. The constant sequence has precisely its conditional moment. -/
theorem _root_.DufetelleMath.MathematicalFinance.reciprocal_conditional_moment_regularity
    {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    (ν : Measure E) [SFinite ν] {l a b r β : ℝ}
    (hla : l < a) (hab : a < b) (hbr : b < r) (hβ : 1 < β)
    (U : CenteredConditionalFibres E Y) (q : E × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hWeak : ∀ᵐ t ∂ν,
      HasWeakScalarDerivativeOnInterval (fun x => U.moment (t,x))
        (fun x => U.moment (t,x) * (U.centeredMean (t,x) + U.priceMean (t,x))) l r)
    (hCenter : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), U.HasCenteringAt (t,x))
    (c CD CN CP : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ⊤)
    (hCD : CD ≠ ⊤) (hCN : CN ≠ ⊤) (hCP : CP ≠ ⊤)
    (hc : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ q (t,x)) :
    let Q := fun t => (volume.restrict (Ioc a b)).withDensity (fun x => q (t,x))
    (∀ᵐ t ∂ν, Q t univ ≤ 1) →
    ((∫⁻ t, (∫⁻ x, U.centeredEnergy (t,x) ∂Q t) ∂ν) ≤ CD) →
    (∀ᵐ t ∂ν, (∫⁻ x, U.inverseMoment β (t,x) ∂Q t) ≤ CN) →
    ((∫⁻ t, (∫⁻ x, U.priceEnergy (t,x) ∂Q t) ∂ν) ≤ CP) →
    ReciprocalConditionalMomentRegularity ν a b (2*β/(1+β)) U.moment := by
  intro Q hMass hD hN hP
  exact conditional_moment_sobolev_of_centered_energies ν hla hab hbr hβ
    (fun _ => U) (fun _ => q) (fun _ => hq) U.moment U.moment_measurable
    (hWeak.mono (fun _ ht _ => ht)) (fun _ => hCenter)
    (ae_of_all _ (fun t => ae_of_all _ (fun x => tendsto_const_nhds)))
    c CD CN CP hc₀ hcfin hCD hCN hCP (fun _ => hc) (fun _ => hMass) (fun _ => hD)
    (fun _ => hN) (fun _ => hP)

/-- A nonnegative joint density admits the normalized kernel `p/q` on
the fibres with finite positive marginal. A probability fibre elsewhere
gives a measurable completion. The last identity recovers the joint
inverse-moment budget by taking `g = V⁻ᵝ`. -/
theorem exists_normalized_conditional_density_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [SFinite η] (y₀ : Y)
    (p : X × Y → ℝ≥0∞) (hp : Measurable p) :
    let q := fun x => ∫⁻ y, p (x,y) ∂η
    ∃ U : Kernel X Y, IsMarkovKernel U ∧
      (∀ x, q x ≠ 0 → q x ≠ ⊤ →
        U x = η.withDensity (fun y => (q x)⁻¹ * p (x,y))) ∧
      ∀ (ξ : Measure X) [SFinite ξ], (∀ᵐ x ∂ξ, q x ≠ ⊤) →
        ∀ g : X × Y → ℝ≥0∞, Measurable g →
          (∫⁻ x, (∫⁻ y, g (x,y) ∂U x) ∂ξ.withDensity q) =
            ∫⁻ w, p w*g w ∂ξ.prod η := by
  intro q
  have hq : Measurable q := hp.lintegral_prod_right'
  let K := (Kernel.const X η).withDensity (fun x y => (q x)⁻¹ * p (x,y))
  have hK (x : X) : K x = η.withDensity (fun y => (q x)⁻¹ * p (x,y)) := by
    exact Kernel.withDensity_apply _ ((hq.inv.comp measurable_fst).mul hp) x
  let A := {x : X | q x ≠ 0 ∧ q x ≠ ⊤}
  have hA : MeasurableSet A := (measurableSet_eq_fun hq measurable_const).compl.inter
    (measurableSet_eq_fun hq measurable_const).compl
  let U := Kernel.piecewise hA K (Kernel.const X (Measure.dirac y₀))
  have hU (x : X) (h₀ : q x ≠ 0) (hfin : q x ≠ ⊤) :
      U x = η.withDensity (fun y => (q x)⁻¹ * p (x,y)) := by
    rw [Kernel.piecewise_apply,ite_eq_left (show x ∈ A from ⟨h₀,hfin⟩),hK]
  have hProb : IsMarkovKernel U := by
    constructor
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨h₀,hfin⟩ := hx
      rw [isProbabilityMeasure_iff,hU x h₀ hfin,withDensity_apply _ MeasurableSet.univ]
      simp only [Measure.restrict_univ]
      have hpx : Measurable (fun y => p (x,y)) := hp.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hpx]
      exact ENNReal.inv_mul_cancel h₀ hfin
    · rw [Kernel.piecewise_apply,ite_eq_right hx]
      infer_instance
  let := hProb
  refine ⟨U,hProb,hU,?_⟩
  intro ξ _ hfin g hg
  have hpg : Measurable (fun w : X × Y => p w*g w) := hp.mul hg
  rw [lintegral_withDensity_eq_lintegral_mul _ hq (hg.lintegral_kernel_prod_right' (κ := U)),
    lintegral_prod _ hpg.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with x hxfin
  have hpx : Measurable (fun y => p (x,y)) := hp.comp (measurable_const.prodMk measurable_id)
  have hgx : Measurable (fun y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
  change q x * (∫⁻ y, g (x,y) ∂U x) = ∫⁻ y, p (x,y) * g (x,y) ∂η
  by_cases hx : q x = 0
  · rw [hx,zero_mul]
    have hzero := (lintegral_eq_zero_iff hpx).1 hx
    refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
    filter_upwards [hzero] with y hy
    change p (x,y) * g (x,y) = 0
    rw [show p (x,y) = 0 from hy,zero_mul]
  · have hpd : Measurable (fun y => (q x)⁻¹ * p (x,y)) := measurable_const.mul hpx
    have hgpd : Measurable (fun y => p (x,y) * g (x,y)) := hpx.mul hgx
    rw [hU _ hx hxfin,lintegral_withDensity_eq_lintegral_mul η hpd hgx]
    simp only [Pi.mul_apply, mul_assoc]
    rw [lintegral_const_mul _ hgpd,← mul_assoc,ENNReal.mul_inv_cancel hx hxfin,one_mul]

end LSV
