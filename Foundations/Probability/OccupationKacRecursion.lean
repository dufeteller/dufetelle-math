/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.OccupationFactorialBudget
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic

/-! Conditional factorial occupation bounds from the ordered time integrals. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.Probability

/-- Ordered-integral recursion for a nonnegative continuous occupation
rate. The future integrated occupation serves as the primitive. -/
theorem occupationTail_ordered_power_of_continuous
    (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t)
    {s T : ℝ} (hs : s ≤ T) (n : ℕ) :
    let A := fun t => ∫ u in t..T, g u
    (ENNReal.ofReal (A s))^(n+1) =
      (↑(n+1):ℝ≥0∞)*(∫⁻ u in Icc s T, ENNReal.ofReal (g u)*(ENNReal.ofReal (A u))^n) := by
  intro A
  have hD (t : ℝ) : HasDerivAt A (-g t) t := by
    have he : A = fun t => -(∫ u in T..t, g u) :=
      funext fun t => intervalIntegral.integral_symm T t
    rw [he]
    exact ((hg.integral_hasStrictDerivAt T t).hasDerivAt).neg
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hDP (t : ℝ) : HasDerivAt (fun z => -(A z)^(n+1))
      ((n+1:ℕ)*(g t*(A t)^n)) t := by
    have h := ((hD t).fun_pow (n+1)).neg
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,mul_neg,neg_neg]
    ring
  have he : (∫ u in Icc s T, g u*(A u)^n) * (n+1:ℕ) = (A s)^(n+1) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs,
      mul_comm,← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDP t)]
    · have hAT : A T = 0 := by simp [A]
      simp [hAT]
    · exact (continuous_const.mul (hg.mul (hAc.pow _))).intervalIntegrable _ _
  have hPos (u : ℝ) (hu : u ≤ T) : 0 ≤ A u :=
    intervalIntegral.integral_nonneg_of_forall hu hg₀
  have hNN : 0 ≤ᵐ[volume.restrict (Icc s T)] (fun u => g u*(A u)^n) :=
    Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Icc)
      (fun u hu => mul_nonneg (hg₀ _) (pow_nonneg (hPos u hu.2) _))
  have hInt : IntegrableOn (fun u => g u*(A u)^n) (Icc s T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (f := fun u => g u*(A u)^n) hs (by finiteness)).1
      ((hg.mul (hAc.pow _)).intervalIntegrable _ _)
  rw [← ENNReal.ofReal_pow (hPos s hs),← he,ENNReal.ofReal_mul (integral_nonneg_of_ae hNN),
    ofReal_integral_eq_lintegral_ofReal hInt hNN,ENNReal.ofReal_natCast,mul_comm]
  congr 1
  apply lintegral_congr_ae
  refine Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Icc) (fun u hu => ?_)
  exact (ENNReal.ofReal_mul (hg₀ u)).trans (congrArg _ (ENNReal.ofReal_pow (hPos u hu.2) n))

/-- The ordered occupation identity and a uniform conditional
first-moment bound give Kac's conditional factorial bounds on the
same filtration. -/
theorem lintegral_occupation_tail_pow_le_factorial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (ν : Measure ℝ) [SFinite ν] (T : ℝ)
    (g A : ℝ → Ω → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) (hA : Measurable (Function.uncurry A))
    (hgAd : ∀ t, Measurable[ℱ t] (g t))
    (O : ℝ≥0∞)
    (hFirst : ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, A t w ∂μ) ≤ O*μ s)
    (hOrdered : ∀ n : ℕ, ∀ t ≤ T, (fun w => (A t w)^(n+1)) =ᵐ[μ]
      fun w => (n+1:ℕ)*(∫⁻ u in Icc t T, g u w*(A u w)^n ∂ν)) :
    ∀ n : ℕ, ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, (A t w)^n ∂μ) ≤ μ s*(n.factorial:ℝ≥0∞)*O^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro t ht s hs
    let C := (n.factorial:ℝ≥0∞)*O^n
    let F := fun p : ℝ × Ω => g p.1 p.2 * (A p.1 p.2)^n
    have hF : Measurable F := hg.mul (hA.pow_const _)
    have hOn : ∀ u ∈ Icc t T, (∫⁻ w in s, F (u,w) ∂μ) ≤ C*(∫⁻ w in s, g u w ∂μ) := by
      intro u hu
      have hsu : MeasurableSet[ℱ u] s := ℱ.mono hu.1 s hs
      have hF₀ : Measurable (fun w => (A u w)^n) :=
        (hA.comp measurable_prodMk_left).pow_const _
      have hB : ∀ r : Set Ω, MeasurableSet[ℱ u] r →
          (∫⁻ w in r, (A u w)^n ∂μ.restrict s) ≤ C*(μ.restrict s) r := by
        intro r hr
        rw [Measure.restrict_restrict (ℱ.le u r hr),Measure.restrict_apply (ℱ.le u r hr)]
        exact (ih u hu.2 (r ∩ s) (hr.inter hsu)).trans_eq (by dsimp only [C]; ac_rfl)
      have h := lintegral_mul_le_of_setLIntegral_le (ℱ.le u) (μ.restrict s) hF₀ (hgAd u) hB
      simpa only [F,mul_comm (g u _)] using h
    have hTime :
        (∫⁻ u in Icc t T, ∫⁻ w in s, F (u,w) ∂μ ∂ν) ≤
          C*(∫⁻ u in Icc t T, ∫⁻ w in s, g u w ∂μ ∂ν) := by
      have hOuter : Measurable (fun u => ∫⁻ w in s, g u w ∂μ) := hg.lintegral_prod_right'
      rw [← lintegral_const_mul _ hOuter]
      exact setLIntegral_mono' measurableSet_Icc hOn
    have hRestrict : μ.restrict s ≤ μ := Measure.restrict_le_self
    have hOrdered₁ := (hOrdered n t ht).filter_mono hRestrict.absolutelyContinuous.ae_le
    have hOrdered₀ := (hOrdered 0 t ht).filter_mono hRestrict.absolutelyContinuous.ae_le
    have hFubini :
        (∫⁻ w in s, ∫⁻ u in Icc t T, F (u,w) ∂ν ∂μ) =
          ∫⁻ u in Icc t T, ∫⁻ w in s, F (u,w) ∂μ ∂ν :=
      (lintegral_lintegral_swap hF.aemeasurable).symm
    have hMean :
        (∫⁻ u in Icc t T, ∫⁻ w in s, g u w ∂μ ∂ν) ≤ O*μ s := by
      have hswap :
          (∫⁻ u in Icc t T, ∫⁻ w in s, g u w ∂μ ∂ν) =
            ∫⁻ w in s, ∫⁻ u in Icc t T, g u w ∂ν ∂μ :=
        lintegral_lintegral_swap hg.aemeasurable
      rw [hswap]
      exact (lintegral_congr_ae (by simpa only [Nat.zero_add,pow_one,pow_zero,mul_one,Nat.cast_one,
        one_mul] using hOrdered₀.symm)).trans_le (hFirst t ht s hs)
    rw [lintegral_congr_ae hOrdered₁,lintegral_const_mul' _ _ (by simp),hFubini]
    calc
      _ ≤ (n+1:ℕ)*(C*(∫⁻ u in Icc t T, ∫⁻ w in s, g u w ∂μ ∂ν)) := by gcongr
      _ ≤ (n+1:ℕ)*(C*(O*μ s)) := by gcongr
      _ = _ := by
        dsimp only [C]
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        ac_rfl

/-- A continuous nonnegative occupation rate has conditional factorial
tail bounds under the single conditional first-moment bound. -/
theorem lintegral_occupation_continuous_tail_pow_le_factorial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (g : ℝ → Ω → ℝ)
    (hg : Measurable (Function.uncurry g)) (hgAd : ∀ t, Measurable[ℱ t] (g t))
    (hCont : ∀ w, Continuous (fun u => g u w)) (hPos : ∀ u w, 0 ≤ g u w)
    (T : ℝ) (O : ℝ≥0∞)
    (hFirst : ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, ENNReal.ofReal (∫ u in t..T, g u w) ∂μ) ≤ O*μ s) :
    ∀ n : ℕ, ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, (ENNReal.ofReal (∫ u in t..T, g u w))^n ∂μ) ≤
        μ s*(n.factorial:ℝ≥0∞)*O^n := by
  let F := fun u w => ENNReal.ofReal (g u w)
  let A := fun t w => ∫⁻ u in Icc t T, F u w
  have hF : Measurable (Function.uncurry F) := hg.ennreal_ofReal
  have hmA : Measurable (Function.uncurry A) := by
    let S : Set ((ℝ × Ω) × ℝ) := {p | p.1.1 ≤ p.2 ∧ p.2 ≤ T}
    let U := fun p : (ℝ × Ω) × ℝ => F p.2 p.1.2
    have hS : MeasurableSet S :=
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hU : Measurable U := hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have h := (hU.indicator hS).lintegral_prod_right' (ν := volume)
    have he : Function.uncurry A = fun p => ∫⁻ u, S.indicator U (p,u) ∂volume := by
      funext p
      change (∫⁻ u in Icc p.1 T, F u p.2) = _
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ Icc p.1 T
      · rw [indicator_of_mem hu,indicator_of_mem (show (p,u) ∈ S from hu)]
      · rw [indicator_of_notMem hu,indicator_of_notMem (show (p,u) ∉ S from hu)]
    rw [he]
    exact h
  have hEq (t : ℝ) (ht : t ≤ T) (w : Ω) : A t w = ENNReal.ofReal (∫ u in t..T, g u w) := by
    have hI : IntegrableOn (fun u => g u w) (Icc t T) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht (by simp)).1 ((hCont w).intervalIntegrable _ _)
    change (∫⁻ u in Icc t T, ENNReal.ofReal (g u w)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun u => hPos u w),
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
  have hFirstA : ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, A t w ∂μ) ≤ O*μ s := by
    intro t ht s hs
    simpa only [hEq t ht] using hFirst t ht s hs
  have hOrdered : ∀ n : ℕ, ∀ t ≤ T, (fun w => (A t w)^(n+1)) =ᵐ[μ]
      fun w => (↑(n+1):ℝ≥0∞)*(∫⁻ u in Icc t T, F u w*(A u w)^n) := by
    intro n t ht
    exact ae_of_all μ fun w => by
      have h := occupationTail_ordered_power_of_continuous (fun u => g u w) (hCont w)
        (fun u => hPos u w) ht n
      change (A t w)^(n+1) = (↑(n+1):ℝ≥0∞)*(∫⁻ u in Icc t T, F u w*(A u w)^n)
      rw [hEq t ht w,h]
      congr 1
      apply lintegral_congr_ae
      apply Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Icc)
      intro u hu
      change ENNReal.ofReal (g u w)*ENNReal.ofReal (∫ r in u..T,g r w)^n = F u w*(A u w)^n
      rw [hEq u hu.2 w]
  intro n t ht s hs
  simpa only [hEq t ht] using
    lintegral_occupation_tail_pow_le_factorial μ ℱ volume T F A hF hmA
      (fun t => (hgAd t).ennreal_ofReal) O hFirstA hOrdered n t ht s hs

end DufetelleMath.Probability
