/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.OccupationKacRecursion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! Sharp conditional moments of occupation of a closed interval. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace DufetelleMath.Probability

/-- Approximation from above transfers factorial occupation estimates
without requiring convergence of the random occupation paths. -/
theorem lintegral_pow_le_factorial_of_occupation_majorants
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (Θ : Ω → ℝ≥0∞) (Θ' : ℕ → Ω → ℝ≥0∞) (O' : ℕ → ℝ≥0∞) (O : ℝ≥0∞)
    (hLim : Tendsto O' atTop (𝓝 O)) (hDom : ∀ k, Θ ≤ᵐ[μ] Θ' k)
    (hBudget : ∀ k n (s : Set Ω), MeasurableSet[m] s →
      (∫⁻ w in s, Θ' k w ^ n ∂μ) ≤ μ s * (n.factorial:ℝ≥0∞) * O' k ^ n) :
    ∀ n (s : Set Ω), MeasurableSet[m] s →
      (∫⁻ w in s, Θ w ^ n ∂μ) ≤ μ s * (n.factorial:ℝ≥0∞) * O^n := by
  intro n s hs
  have hT : Tendsto (fun k => μ s * (n.factorial:ℝ≥0∞) * (O' k)^n) atTop
      (𝓝 (μ s * (n.factorial:ℝ≥0∞) * O^n)) :=
    ((ENNReal.continuous_const_mul (a := μ s*(n.factorial:ℝ≥0∞))
      (ENNReal.mul_ne_top (measure_ne_top μ s) (by simp))).tendsto _).comp (ENNReal.Tendsto.pow hLim)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hT
  filter_upwards with k
  have hAE : Θ ≤ᵐ[μ.restrict s] Θ' k :=
    (Measure.restrict_le_self : μ.restrict s ≤ μ).absolutelyContinuous.ae_le (hDom k)
  exact (lintegral_mono_ae (hAE.mono fun w hw =>
    pow_le_pow_left' hw n)).trans (hBudget k n s hs)

/-- A continuous compactly supported cutoff, equal to one on the closed
interval and of mass at most its length plus twice the margin. -/
theorem exists_continuous_closedInterval_majorant
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x ∈ Icc a b, g x = 1) ∧ (∫ x, g x) ≤ b-a+2*ε := by
  let g := fun x => min 1 (max 0 (1-max (a-x) (x-b)/ε))
  have hG : Continuous g := by dsimp [g]; fun_prop
  have h01 (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hOne (x : ℝ) (hx : x ∈ Icc a b) : g x = 1 := by
    apply min_eq_left
    have hGap : max (a-x) (x-b) ≤ 0 :=
      max_le (sub_nonpos.mpr hx.1) (sub_nonpos.mpr hx.2)
    exact (show 1 ≤ 1-max (a-x) (x-b)/ε by
      linarith only [div_nonpos_of_nonpos_of_nonneg hGap hε.le]).trans (le_max_right _ _)
  let K := Icc (a-ε) (b+ε)
  have hK : IsCompact K := isCompact_Icc
  have hZero (x : ℝ) (hx : x ∉ K) : g x = 0 := by
    have hGap : ε ≤ max (a-x) (x-b) := by
      by_contra! hn
      exact hx ⟨by linarith only [hn,le_max_left (a-x) (x-b)],
        by linarith only [hn,le_max_right (a-x) (x-b)]⟩
    have hDiv := (le_div_iff₀ hε).2 (by simpa using hGap : 1*ε ≤ max (a-x) (x-b))
    dsimp only [g]
    rw [max_eq_left (sub_nonpos.mpr hDiv),min_eq_right zero_le_one]
  have hS : HasCompactSupport g :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => not_not.mp fun hn => hx (hZero x hn)) hK.isClosed)
  refine ⟨g,hG,hS,h01,hOne,?_⟩
  have hI : Integrable g volume := hG.integrable_of_hasCompactSupport hS
  have hJK : Integrable (K.indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrableOn_const (C := (1:ℝ)) (μ := volume) hK.measure_ne_top).integrable_indicator
      hK.isClosed.measurableSet
  have hLe : g ≤ K.indicator (fun _ : ℝ => (1:ℝ)) := fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact (h01 x).2
    · rw [indicator_of_notMem hx,hZero x hx]
  refine (integral_mono hI hJK hLe).trans_eq ?_
  rw [integral_indicator hK.isClosed.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  change volume.real (Icc (a-ε) (b+ε)) = _
  rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

/-- A first-moment estimate for every continuous compactly supported
spatial weight yields the sharp conditional factorial bound for
occupation of a closed interval. The adapted path and the occupation
rate are jointly measurable and have continuous paths. -/
theorem lintegral_closedInterval_occupation_pow_le_factorial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (X R : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X)) (hR : Measurable (Function.uncurry R))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hRad : ∀ t, Measurable[ℱ t] (R t))
    (hXC : ∀ w, Continuous (fun t => X t w)) (hRC : ∀ w, Continuous (fun t => R t w))
    (hR₀ : ∀ t w, 0 ≤ R t w)
    {a b : ℝ} (hab : a ≤ b) (T : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hSmoothBudget : ∀ (g : ℝ → ℝ), Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
        (∫⁻ w in s, ENNReal.ofReal (∫ u in t..T, R u w * g (X u w)) ∂μ)
          ≤ ENNReal.ofReal (c*∫ x, g x)*μ s) :
    let Θ := fun t w => ∫⁻ u in Icc t T,
      ENNReal.ofReal (R u w * (Icc a b).indicator (fun _ : ℝ => (1:ℝ)) (X u w))
    ∀ n : ℕ, ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, Θ t w ^ n ∂μ) ≤ μ s*(n.factorial:ℝ≥0∞)*(ENNReal.ofReal (c*(b-a)))^n := by
  intro Θ
  let ε : ℕ → ℝ := fun k => (1/2)^k
  have hε₀ (k : ℕ) : 0 < ε k := pow_pos (by norm_num) _
  choose g hg hgS hgI hgOne hgBound using fun k => exists_continuous_closedInterval_majorant hab (hε₀ k)
  let G := fun k u w => R u w * g k (X u w)
  let O := fun k => ENNReal.ofReal (c*(b-a+2*ε k))
  let A := fun k t w => ENNReal.ofReal (∫ u in t..T, G k u w)
  have hLim : Tendsto O atTop (𝓝 (ENNReal.ofReal (c*(b-a)))) := by
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hGap : Tendsto (fun k => b-a+2*ε k) atTop (𝓝 (b-a)) := by
      simpa only [mul_zero,add_zero] using ((hε.const_mul (2:ℝ)).const_add (b-a))
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hGap.const_mul c)
  have hG (k : ℕ) : Measurable (Function.uncurry (G k)) :=
    hR.mul ((hg k).measurable.comp hX)
  have hGad (k : ℕ) (u : ℝ) : Measurable[ℱ u] (G k u) :=
    (hRad u).mul ((hg k).measurable.comp (hXad u))
  have hGC (k : ℕ) (w : Ω) : Continuous (fun u => G k u w) :=
    (hRC w).mul ((hg k).comp (hXC w))
  have hG₀ (k : ℕ) (u : ℝ) (w : Ω) : 0 ≤ G k u w :=
    mul_nonneg (hR₀ u w) (hgI k (X u w)).1
  have hFirst (k : ℕ) (t : ℝ) (ht : t ≤ T) (s : Set Ω) (hs : MeasurableSet[ℱ t] s) :
      (∫⁻ w in s, A k t w ∂μ) ≤ O k*μ s :=
    (hSmoothBudget (g k) (hg k) (hgS k) (fun x => (hgI k x).1) t ht s hs).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hgBound k) hc)) (zero_le : 0 ≤ μ s))
  have hFact (k : ℕ) :=
    lintegral_occupation_continuous_tail_pow_le_factorial μ ℱ (G k) (hG k)
      (hGad k) (hGC k) (hG₀ k) T (O k) (hFirst k)
  have hDom (k : ℕ) (t : ℝ) (ht : t ≤ T) (w : Ω) : Θ t w ≤ A k t w := by
    have hi : IntegrableOn (fun u => G k u w) (Icc t T) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht (by simp)).1 ((hGC k w).intervalIntegrable _ _)
    have hEq : A k t w = ∫⁻ u in Icc t T, ENNReal.ofReal (G k u w) := by
      change ENNReal.ofReal (∫ u in t..T, G k u w) = _
      rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => hG₀ k u w))
    rw [hEq]
    apply lintegral_mono
    intro u
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hR₀ u w))
    by_cases h : X u w ∈ Icc a b
    · rw [indicator_of_mem h,hgOne k _ h]
    · rw [indicator_of_notMem h]
      exact (hgI k _).1
  intro n t ht s hs
  exact lintegral_pow_le_factorial_of_occupation_majorants μ (Θ t) (fun k => A k t)
    O _ hLim (fun k => ae_of_all _ (hDom k t ht))
    (fun k j v hv => hFact k j t ht v hv) n s hs

end DufetelleMath.Probability
