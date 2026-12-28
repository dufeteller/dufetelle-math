/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic

/-! Ordered time kernels for square payoffs of integrated drifts. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem ae_ne_priceKernel_diagonal (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
  rw [ae_iff]
  simp only [not_not]
  have he : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.prod_apply he]
  have hSection (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, eq_comm]
  simp_rw [hSection, measure_singleton, lintegral_zero]

/-- The diagonal has no mass in the square of a nonatomic time measure.
A symmetric integrable integrand therefore has twice its strict lower
triangle integral as its full product integral. -/
theorem integral_symmetric_eq_double_ordered (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (F : ℝ × ℝ → ℝ) (hF : Integrable F (μ.prod μ)) (hSym : ∀ z, F z.swap = F z) :
    (∫ z, F z ∂μ.prod μ) = 2 * (∫ z in {z : ℝ × ℝ | z.1 < z.2}, F z ∂μ.prod μ) := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let B : Set (ℝ × ℝ) := {z | z.2 < z.1}
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hB : MeasurableSet B := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hDisjoint : Disjoint A B := Set.disjoint_left.mpr fun z az bz => by
    change z.1 < z.2 at az
    change z.2 < z.1 at bz
    exact lt_asymm az bz
  have hFull : A ∪ B =ᵐ[μ.prod μ] univ := by
    filter_upwards [ae_ne_priceKernel_diagonal μ] with z hz
    exact propext (iff_of_true (lt_or_gt_of_ne hz) (mem_univ z))
  have hSwap : (∫ z in B, F z ∂μ.prod μ) = ∫ z in A, F z ∂μ.prod μ := by
    rw [← integral_indicator hB,← integral_indicator hA]
    have he (z : ℝ × ℝ) : B.indicator F z.swap = A.indicator F z := by
      by_cases hz : z ∈ A
      · have hb : z.swap ∈ B := hz
        rw [indicator_of_mem hb, indicator_of_mem hz, hSym]
      · have hb : z.swap ∉ B := hz
        rw [indicator_of_notMem hb, indicator_of_notMem hz]
    have h := integral_prod_swap (μ := μ) (ν := μ) (B.indicator F)
    simp_rw [he] at h
    exact h.symm
  have hUnion := setIntegral_union hDisjoint hB hF.integrableOn hF.integrableOn
  rw [setIntegral_congr_set hFull, setIntegral_univ, hSwap] at hUnion
  rw [hUnion, two_mul]

/-- Integration of the two drift factors can be restricted to the ordered
triangle. Applied in `L²` of the probability space, this converts the square
of the accumulated drift to the half-moment kernel in §22.1. -/
theorem sq_norm_integral_eq_double_ordered_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] (F : ℝ → H) (hF : Integrable F μ) :
    ‖∫ t, F t ∂μ‖^2 = 2 * (∫ z in {z : ℝ × ℝ | z.1 < z.2}, ⟪F z.1, F z.2⟫_ℝ ∂μ.prod μ) := by
  let k := fun z : ℝ × ℝ => ⟪F z.1, F z.2⟫_ℝ
  have hDom := hF.norm.mul_prod hF.norm
  have hMeas : AEStronglyMeasurable k (μ.prod μ) := hF.aestronglyMeasurable.comp_fst.inner hF.aestronglyMeasurable.comp_snd
  have hI : Integrable k (μ.prod μ) := hDom.mono' hMeas (ae_of_all _ fun z => norm_inner_le_norm (F z.1) (F z.2))
  calc
    ‖∫ t, F t ∂μ‖^2 = ⟪∫ t, F t ∂μ, ∫ t, F t ∂μ⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ z, k z ∂μ.prod μ := by
      rw [integral_prod _ hI]
      simp_rw [k, integral_inner hF]
      rw [← integral_inner hF (∫ t, F t ∂μ)]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    _ = _ := integral_symmetric_eq_double_ordered μ k hI (fun _ => real_inner_comm _ _)

/-- The scalar square decomposition used for the marked forward variance
swaps. `D` is the instantaneous martingale contribution, `H` is the
integrated ordered drift contribution and `C` is the signed crossed
martingale and drift kernel. -/
theorem sq_norm_markedForwardRate_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N I : H) (D drift crossed : ℝ)
    (hN : ‖N‖^2 = D) (hDrift : ‖I‖^2 = 2 * drift) (hCross : ⟪N, I⟫_ℝ = -crossed) :
    ‖N-(1 / 2:ℝ) • I‖^2 = D+drift / 2+crossed := by
  simp only [← real_inner_self_eq_norm_sq (N-(1 / 2:ℝ) • I), inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm N I,
    real_inner_self_eq_norm_sq, hN, hCross, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2),
    mul_pow, hDrift]
  ring

/-- The nonlocal square payoff after specifying its chronological cross
pairing. The two stochastic inputs are the isometry for the martingale
and the conditional covariance against each future drift value. -/
theorem sq_norm_markedForwardRate_eq_ordered_kernels {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (N : H) (G : ℝ → H) (diagonal : ℝ → ℝ) (crossed : ℝ × ℝ → ℝ)
    (hG : Integrable G μ) (hCross : Integrable crossed (μ.prod μ))
    (hN : ‖N‖^2 = ∫ t, diagonal t ∂μ)
    (hChronological : ∀ᵐ t ∂μ, ⟪N, G t⟫_ℝ = -∫ s in Iio t, crossed (s, t) ∂μ) :
    ‖N-(1 / 2:ℝ) • (∫ t, G t ∂μ)‖^2 = (∫ t, diagonal t ∂μ)+
        ∫ z in {z : ℝ × ℝ | z.1 < z.2}, ⟪G z.1, G z.2⟫_ℝ / 2+crossed z ∂μ.prod μ := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let pair := fun z : ℝ × ℝ => ⟪G z.1, G z.2⟫_ℝ
  have hPairInt : Integrable pair (μ.prod μ) := (hG.norm.mul_prod hG.norm).mono'
    (hG.aestronglyMeasurable.comp_fst.inner hG.aestronglyMeasurable.comp_snd)
    (ae_of_all _ fun z => norm_inner_le_norm (G z.1) (G z.2))
  have hCrossInner : ⟪N,∫ t, G t ∂μ⟫_ℝ = -(∫ z in A, crossed z ∂μ.prod μ) := by
    rw [← integral_inner hG N, integral_congr_ae hChronological, integral_neg,← integral_indicator hA,
      integral_prod_symm _ (hCross.indicator hA)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t => (integral_indicator (f := fun s => crossed (s, t)) measurableSet_Iio).symm
  have hPrice := sq_norm_markedForwardRate_eq N (∫ t, G t ∂μ)
    (∫ t, diagonal t ∂μ) (∫ z in A, pair z ∂μ.prod μ) (∫ z in A, crossed z ∂μ.prod μ)
    hN (sq_norm_integral_eq_double_ordered_inner μ G hG) hCrossInner
  rw [integral_add (f := fun z => pair z / 2) (g := crossed) (hPairInt.integrableOn.div_const 2) hCross.integrableOn,
    integral_div]
  exact hPrice.trans (by ring)

/-- The market price kernel for a single deterministic observation mark.
The stochastic premises are its martingale isometry and the ordered
martingale / forward-factor covariance. The half-covariance convention for
`B₂` is used directly. -/
theorem sq_norm_markedForwardRate_eq_market_kernels {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (N : H) (V : ℝ → H) (g b m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (hG : Integrable (fun t => (g t * b t) • V t) μ)
    (hB₂ : ∀ s t, ⟪V s, V t⟫_ℝ = 2 * B₂ (s, t))
    (hN : ‖N‖^2 = ∫ t, (g t)^2 * b t * m t ∂μ)
    (hCross : Integrable (fun z => g z.1 * g z.2 * b z.2 * C z * Real.sqrt (b z.1)) (μ.prod μ))
    (hChronological : ∀ᵐ t ∂μ, ⟪N, (g t * b t) • V t⟫_ℝ =
      -∫ s in Iio t, g s * g t * b t * C (s, t) * Real.sqrt (b s) ∂μ) :
    ‖N-(1 / 2:ℝ) • (∫ t, (g t * b t) • V t ∂μ)‖^2 = (∫ t, (g t)^2 * b t * m t ∂μ)+
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, g z.1 * g z.2 * b z.2 * (B₂ z * b z.1+C z * Real.sqrt (b z.1)) ∂μ.prod μ := by
  have h := sq_norm_markedForwardRate_eq_ordered_kernels μ N (fun t => (g t * b t) • V t)
    (fun t => (g t)^2 * b t * m t) (fun z => g z.1 * g z.2 * b z.2 * C z * Real.sqrt (b z.1)) hG hCross hN hChronological
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [real_inner_smul_left, real_inner_smul_right, hB₂]
    ring

/-- A portfolio of marked squares with signed weights has the observation
kernel given by the corresponding sum of products of the marks. -/
theorem sum_markedForwardRate_eq_portfolio_kernels {ι : Type*}
    (marks : Finset ι) (p : ι → ℝ) (g : ι → ℝ → ℝ)
    (μ : Measure ℝ) (P : ι → ℝ) (D : ℝ → ℝ) (K : ℝ × ℝ → ℝ)
    (hD : ∀ i ∈ marks, Integrable (fun t => g i t * g i t * D t) μ)
    (hK : ∀ i ∈ marks, IntegrableOn (fun z => g i z.1 * g i z.2 * K z)
      {z : ℝ × ℝ | z.1 < z.2} (μ.prod μ))
    (hPrice : ∀ i ∈ marks, P i = (∫ t, g i t * g i t * D t ∂μ) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, g i z.1 * g i z.2 * K z ∂μ.prod μ) :
    let W := fun s t => ∑ i ∈ marks, p i * g i s * g i t
    (∑ i ∈ marks, p i * P i) = (∫ t, W t t * D t ∂μ) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, W z.1 z.2 * K z ∂μ.prod μ := by
  dsimp only
  simp_rw [Finset.sum_mul]
  have hDsum := integral_finsetSum (μ := μ) marks
    (f := fun i t => p i * (g i t * g i t * D t))
    (fun i hi => (hD i hi).const_mul (p i))
  have hKsum := integral_finsetSum
    (μ := (μ.prod μ).restrict {z : ℝ × ℝ | z.1 < z.2}) marks
    (f := fun i z => p i * (g i z.1 * g i z.2 * K z))
    (fun i hi => (hK i hi).const_mul (p i))
  simp_rw [mul_assoc] at hDsum hKsum ⊢
  rw [hDsum, hKsum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := hPrice i hi
  simp_rw [mul_assoc] at hp
  rw [hp, mul_add, integral_const_mul, integral_const_mul]

private theorem integral_ordered_section_eq {u t : ℝ} (ht : t ∈ Ioc 0 u)
    (K : ℝ × ℝ → ℝ) :
    (∫ s in Iio t, K (s, t) ∂volume.restrict (Ioc 0 u)) = ∫ s in 0..t, K (s, t) := by
  rw [Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext s
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2,⟨h.1, h.2.le.trans ht.2⟩⟩⟩

/-- On a maturity prefix, the strict product triangle is the ordinary
iterated time integral. The missing endpoint of the inner integral has
zero Lebesgue mass. -/
theorem integral_ordered_eq_intervalIntegral {u : ℝ} (hu : 0 ≤ u) (K : ℝ × ℝ → ℝ)
    (hK : Integrable K ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u)))) :
    (∫ z in {z : ℝ × ℝ | z.1 < z.2}, K z
      ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))) =
      ∫ t in 0..u, ∫ s in 0..t, K (s, t) := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  rw [← integral_indicator hA, integral_prod_symm _ (hK.indicator hA),
    intervalIntegral.integral_of_le hu]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change (∫ s, (Iio t).indicator (fun s => K (s, t)) s ∂volume.restrict (Ioc 0 u)) =
    ∫ s in 0..t, K (s, t)
  rw [integral_indicator measurableSet_Iio]
  exact integral_ordered_section_eq ht K

/-- For an integrable diagonal and product kernel the corresponding
unmarked price is an absolutely continuous maturity curve. Its
almost-everywhere derivative is the diagonal plus the integral of the
ordered kernel over the earlier time. -/
theorem maturityPrice_eq_primitive_and_ae_hasDerivAt {T : ℝ} (hT : 0 ≤ T)
    (D : ℝ → ℝ) (K : ℝ × ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 T)
    (hK : Integrable K ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)))) :
    let price := fun u => (∫ t in 0..u, D t) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, K z
        ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))
    let rate := fun t => D t + ∫ s in 0..t, K (s, t)
    EqOn price (fun u => ∫ t in 0..u, rate t) (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval price 0 T ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt price (rate t) t) := by
  dsimp only
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let μ := volume.restrict (Ioc 0 T)
  let earlier := fun t => ∫ s in 0..t, K (s, t)
  let price := fun u => (∫ t in 0..u, D t) +
    ∫ z in A, K z ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hEarlier : IntervalIntegrable earlier volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine ((hK.indicator hA).swap.integral_prod_left).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
    change (∫ s, (Iio t).indicator (fun s => K (s, t)) s ∂μ) = earlier t
    rw [integral_indicator measurableSet_Iio]
    exact integral_ordered_section_eq ht K
  let rate := fun t => D t + earlier t
  have hRate : IntervalIntegrable rate volume 0 T := hD.add hEarlier
  have hEq : EqOn price (fun u => ∫ t in 0..u, rate t) (Icc 0 T) := by
    intro u hu
    have huμ : volume.restrict (Ioc 0 u) ≤ μ :=
      Measure.restrict_mono (Ioc_subset_Ioc_right hu.2) le_rfl
    have huK := hK.mono_measure (Measure.prod_mono huμ huμ)
    have hdu := hD.mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
    have heu := hEarlier.mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
    dsimp only [price, rate]
    rw [integral_ordered_eq_intervalIntegral hu.1 K huK, intervalIntegral.integral_add hdu heu]
  have h0 : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  refine ⟨hEq, ?_, ?_⟩
  · exact (hRate.absolutelyContinuousOnInterval_intervalIntegral h0).congr
      (by rw [uIcc_of_le hT]; exact hEq.symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hRate.ae_hasDerivAt_integral] with t ht hDeriv
    have hAt := hDeriv (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht) 0 h0
    exact hAt.congr_of_eventuallyEq
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun u hu => hEq (Ioo_subset_Icc_self hu)))

/-- With no observation mark, the maturity derivative has the prescribed
Volterra form `b(t) f_b(t)`. -/
theorem ae_hasDerivAt_logSquareMaturity_eq_volterra {T : ℝ} (hT : 0 ≤ T)
    (b m : ℝ → ℝ) (B₂ C : ℝ × ℝ → ℝ)
    (hD : IntervalIntegrable (fun t => b t * m t) volume 0 T)
    (hK : Integrable (fun z => b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1)))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)))) :
    let price := fun u => (∫ t in 0..u, b t * m t) +
      ∫ z in {z : ℝ × ℝ | z.1 < z.2}, b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))
        ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))
    AbsolutelyContinuousOnInterval price 0 T ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt price
        (b t * (m t + ∫ s in 0..t, B₂ (s, t) * b s + C (s, t) * Real.sqrt (b s))) t) := by
  obtain ⟨_, hAC, hDeriv⟩ := maturityPrice_eq_primitive_and_ae_hasDerivAt hT
    (fun t => b t * m t) (fun z => b z.2 * (B₂ z * b z.1 + C z * Real.sqrt (b z.1))) hD hK
  refine ⟨hAC, ?_⟩
  filter_upwards [hDeriv] with t ht
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  exact ht

end DufetelleMath.MathematicalFinance
