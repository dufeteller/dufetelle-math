/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarFatou
import LSV.Calibration.V5.ScoreSource

/-!
# Dyadic estimates for all real powers of the same Borel score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

variable {p s : ℝ}


open LSV.Interval

theorem finite_on_bands {E : ℝ → ℝ≥0∞} (hT : 0 < T) (hm : Measurable E)
    (hi : ∀ τ > 0, 2*τ ≤ T → (∫⁻ t in Ioc τ (2*τ), E t) ≠ ∞) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc 0 T ∧ E t ≠ ∞ := by
  let τ (n : ℕ) := T/2 * (1/2:ℝ)^n
  let S (n : ℕ) := Ioc (τ n) (2*τ n)
  have hτ (n : ℕ) : 0 < τ n := by unfold τ; positivity
  have hτ' (n : ℕ) : 2*τ n ≤ T := by
    unfold τ
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have cover : Ioc 0 T ⊆ ⋃ n, S n := by
    intro t ht
    have tend : Tendsto τ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1)).const_mul (T/2)
    obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds ht.1)).exists
    induction n with
    | zero => exact mem_iUnion.mpr ⟨0,hn,ht.2.trans_eq (by simp [τ]; ring)⟩
    | succ n ih =>
      rcases lt_or_ge (τ n) t with hh|hh
      · exact ih hh
      exact mem_iUnion.mpr ⟨n+1,hn,hh.trans_eq (by unfold τ; rw [pow_succ]; ring)⟩

  have he (n : ℕ) : ∀ᵐ t ∂volume, t ∈ S n → E t < ∞ :=
    (ae_restrict_iff' measurableSet_Ioc).mp (ae_lt_top hm (hi _ (hτ n) (hτ' n)))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_all_iff.mpr he)]
    with t ht ht'
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cover ht)
  exact ⟨ht,(ht' n hn).ne⟩

theorem band_sqrt {K : ℝ} {f : ℝ → ℝ} {E : ℝ → ℝ≥0∞}
    (hm : Measurable E) (hf : Measurable f) (hK : 0 < K)
    (h : ∀ τ > 0, 2*τ ≤ T → (∫⁻ t in Ioc τ (2*τ), E t) ≤ ENNReal.ofReal (K*τ^(1-p*2/2)))
    (hs : ∀ t ∈ Ioc 0 T, E t ≠ ∞ → f t ^ 2 ≤ (E t).toReal) :
    ScoreBands T p (√K) f := by
  intro τ hτ ht
  have he := h τ hτ ht
  have hh := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hh
  have hu : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), f t ^ 2 ≤ (E t).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_lt_top hm hh] with t ht' h'
    exact hs t ⟨hτ.trans ht'.1,ht'.2.trans ht⟩ h'.ne
  have hv : IntegrableOn (fun t => f t^2) (Ioc τ (2*τ)) :=
    hi.mono' (hf.pow_const 2).aestronglyMeasurable (hu.mono fun t h₁ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h₁)
  have hl : MemLp f 2 (volume.restrict (Ioc τ (2*τ))) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hv
  have hw := square_integral_le_mass_mul_square _ _ hl.norm
  have hx := integral_mono_ae hv hi hu
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hh)] at hx
  have hp := hx.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) he)
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    show 2*τ-τ=τ by ring,ENNReal.toReal_ofReal hτ.le,Real.norm_eq_abs,sq_abs] at hw
  refine ⟨hl.integrable (by norm_num),?_⟩
  simp only [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hK.le,← rpow_mul_natCast hτ.le,
    show (1-p/2)*(↑(2:ℕ) : ℝ) = 1-p*2/2+1 by norm_num; ring,rpow_add_one hτ.ne']
  exact hw.trans ((mul_le_mul_of_nonneg_left hp hτ.le).trans_eq (by ring))

def scorePower (q : PriceDensity T Q) (p t : ℝ) :=
  ∫ x, |q.score (t,x)|^p ∂(Q t : Measure ℝ)

theorem Elliptic.uniform_scores (A : Elliptic a T) (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : Field} (H : Elliptic a T), A.SameBounds H →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ q : PriceDensity T Q, ScoreBands T p K (scorePower q p) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), SectionDerivative univ
          (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x)) ∧
          Integrable (fun x => |q.score (t,x)|^p) (Q t : Measure ℝ) := by
  have hp' : 1 < p*2 := by linarith
  obtain ⟨K,hK,hu₁⟩ := A.uniform_fatou hT hp'
  refine ⟨√K,by positivity,?_⟩
  intro a H heq Q hQ q
  have h := hu₁ H heq hQ
  let E := limitCost a Q (p*2)
  have hm := limitCost_measurable H.measurable hQ.1 (p*2)
  have hf : Measurable (fun z => |q.score z|^p) :=
    (continuous_abs.measurable.comp q.score_measurable).pow_const _
  have hx (t : ℝ) (ht : t ∈ Ioc 0 T) (he : E t ≠ ∞) :
      SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x)) ∧
      Integrable (fun x => |q.score (t,x)|^p) (Q t : Measure ℝ) ∧
      (scorePower q p t)^2 ≤ (E t).toReal := by
    have hrs := Real.HolderConjugate.conjExponent hp'
    obtain ⟨ha,hd,hi,hb⟩ := q.score_of_bound ht (H.limit_bound hQ hrs ht he) hrs ENNReal.toReal_nonneg
    let f (x : ℝ) := |q.score (t,x)|^p
    have h₀ : ∀ᵐ x ∂(Q t : Measure ℝ), 0 ≤ f x :=
      ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _
    have hi' : Integrable (fun x => f x ^ (2:ℝ)) (Q t : Measure ℝ) := by
      simp only [f,← rpow_mul (abs_nonneg _)]
      exact hi
    have hh := probability_integrable_of_power f _ (by norm_num)
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable h₀ hi'
    have hu := probability_mean_power_le f _ (by norm_num) h₀ hh hi'
    rw [rpow_two] at hu
    simp only [f,← rpow_mul (abs_nonneg _)] at hu
    refine ⟨?_,hh,hu.trans hb⟩
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,Filter.EventuallyEq.rfl,ha,hd⟩
  refine ⟨band_sqrt hm (scalar_narrow_pairing_measurable Q hQ.1 _ hf).measurable hK
    h (fun t ht he => (hx t ht he).2.2),?_⟩
  have hh := finite_on_bands hT hm (fun τ hτ ht =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h τ hτ ht))
  exact hh.mono fun t ht => ⟨(hx t ht.1 ht.2).1,(hx t ht.1 ht.2).2.1⟩

theorem Elliptic.scores (H : Elliptic a T) (hT : 0 < T) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ q : PriceDensity T Q, ScoreBands T p K (scorePower q p) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), SectionDerivative univ
          (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x)) ∧
          Integrable (fun x => |q.score (t,x)|^p) (Q t : Measure ℝ) := by
  obtain ⟨K,hK,h⟩ := H.uniform_scores hT hp
  exact ⟨K,hK,h H H.same⟩

end
end LSV.Calibration.V5
