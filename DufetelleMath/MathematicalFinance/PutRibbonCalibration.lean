/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FixedStrikeSmileRank
import Foundations.Analysis.LipschitzInverseDerivative
import Foundations.Analysis.MixedSchurComplement
import Foundations.Analysis.PreconditionedResidualRadii
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The multi-strike variance chart and its compensated market inverse. -/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The wings of a finite put ribbon admit disjoint compact chart
profiles whose supports avoid the at-the-money log strike. -/
theorem exists_disjoint_putRibbon_profiles
    {I : Type*} [Fintype I] [DecidableEq I]
    (k : Option I → ℝ) (hk : Function.Injective k) :
    ∃ φ : I → ℝ → ℝ,
      (∀ i, HasCompactSupport (φ i) ∧ ContDiff ℝ ∞ (φ i) ∧ range (φ i) ⊆ Icc 0 1) ∧
      (∀ i j, φ i (k (some j)) = if i = j then 1 else 0) ∧
      (∀ i, k none ∉ tsupport (φ i)) ∧
      Pairwise (fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j))) := by
  classical
  let pairs := (Finset.univ : Finset (Option I × Option I)).filter fun z => z.1 ≠ z.2
  let distances := insert 1 (pairs.image fun z => dist (k z.1) (k z.2))
  have hNon : distances.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let r := distances.min' hNon
  have hr : 0 < r := by
    have hmem := Finset.min'_mem distances hNon
    rcases Finset.mem_insert.mp hmem with h₁ | h₂
    · change 0 < distances.min' hNon
      rw [h₁]
      exact zero_lt_one
    · obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h₂
      have hne := (Finset.mem_filter.mp hz).2
      change 0 < distances.min' hNon
      rw [← hz']
      exact dist_pos.mpr (fun h => hne (hk h))
  have hSep {i j : Option I} (hij : i ≠ j) : r ≤ dist (k i) (k j) :=
    Finset.min'_le distances _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩))
  let B (i : I) : ContDiffBump (k (some i)) :=
    ⟨r/6,r/3,by positivity,by linarith⟩
  have hSupp (i : I) : tsupport (B i) = closedBall (k (some i)) (r/3) := by
    rw [(B i).tsupport_eq]
  have hAvoid (i : I) : k none ∉ tsupport (B i) := by
    rw [hSupp,mem_closedBall]
    have h := hSep (show (none : Option I) ≠ some i by simp)
    linarith
  have hDisjoint : Pairwise (fun i j => Disjoint (tsupport (B i)) (tsupport (B j))) := by
    intro i j hij
    rw [hSupp,hSupp,Set.disjoint_left]
    intro x hxi hxj
    have h := dist_triangle (k (some i)) x (k (some j))
    rw [dist_comm (k (some i)) x] at h
    have hs := hSep (fun he => hij (Option.some.inj he))
    have hi := mem_closedBall.mp hxi
    have hj := mem_closedBall.mp hxj
    linarith
  refine ⟨fun i => B i,fun i => ⟨(B i).hasCompactSupport,(B i).contDiff,fun _ h => by obtain ⟨x,rfl⟩ := h; exact ⟨(B i).nonneg,(B i).le_one⟩⟩,
    ?_,hAvoid,hDisjoint⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [ite_true] using (B i).one_of_mem_closedBall (mem_closedBall_self (by positivity : 0 ≤ r/6))
  · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim)]
    apply image_eq_zero_of_notMem_tsupport
    rw [hSupp,mem_closedBall]
    have h := hSep (fun he : some j = some i => hij (Option.some.inj he).symm)
    linarith

/-- Pre-trace columns control the wing premiums, while after the
trace each independent time curve is interpolated at its own strike. -/
noncomputable def putRibbonVarianceChart {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (t x : ℝ) : ℝ :=
  h₀ t + if t < τ then window.indicator e t * ∑ i, θ i * φ i x
    else ∑ i, (h i t-h₀ t) * φ i x

theorem measurable_putRibbonVarianceChart {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (hWindow : MeasurableSet window) (he : Measurable e)
    (hh₀ : Measurable h₀) (hh : ∀ i, Measurable (h i)) (hφ : ∀ i, Measurable (φ i)) :
    Measurable (Function.uncurry (putRibbonVarianceChart τ window e h₀ θ h φ)) := by
  apply (hh₀.comp measurable_fst).add
  apply Measurable.ite (measurable_fst measurableSet_Iio)
  · exact ((he.indicator hWindow).comp measurable_fst).mul
      (Finset.measurable_fun_sum _ fun i _ => (hφ i).comp measurable_snd |>.const_mul _)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (((hh i).sub hh₀).comp measurable_fst).mul ((hφ i).comp measurable_snd)

theorem putRibbonVarianceChart_atm {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) {x₀ : ℝ} (hφ : ∀ i, φ i x₀ = 0) (t : ℝ) :
    putRibbonVarianceChart τ window e h₀ θ h φ t x₀ = h₀ t := by
  unfold putRibbonVarianceChart
  split <;> simp [hφ]

theorem putRibbonVarianceChart_wing {I : Type*} [Fintype I] [DecidableEq I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (k : I → ℝ) (hφ : ∀ i j, φ i (k j) = if i=j then 1 else 0)
    (j : I) {t : ℝ} :
    (τ ≤ t → putRibbonVarianceChart τ window e h₀ θ h φ t (k j) = h j t) ∧
      (t < τ → putRibbonVarianceChart τ window e h₀ θ h φ t (k j) =
        h₀ t + window.indicator e t * θ j) := by
  refine ⟨fun ht => ?_,fun ht => ?_⟩
  · simp [putRibbonVarianceChart,not_lt.mpr ht,hφ,mul_ite]
  · simp [putRibbonVarianceChart,ht,hφ,mul_ite]

theorem putRibbonVarianceChart_before_window {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) {t : ℝ} (ht : t < τ) (hw : t ∉ window) (x : ℝ) :
    putRibbonVarianceChart τ window e h₀ θ h φ t x = h₀ t := by
  simp [putRibbonVarianceChart,ht,hw]

private theorem sum_putRibbon_profile_eq_single {I : Type*} [Fintype I] [DecidableEq I]
    {φ : I → ℝ → ℝ} (hD : Pairwise (fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j))))
    (v : I → ℝ) {x : ℝ} {i : I} (hx : φ i x ≠ 0) :
    (∑ j, v j * φ j x) = v i * φ i x := by
  apply Finset.sum_eq_single i
  · intro j _ hj
    have hZero : φ j x = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (hD hj) (subset_closure hn) (subset_closure hx)
    rw [hZero,mul_zero]
  · simp

/-- At most one wing is active at a spatial point. The late chart
is therefore a convex interpolation of two bounded rates. -/
theorem abs_putRibbonVarianceChart_le {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (hD : Pairwise (fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j))))
    (hφ : ∀ i x, φ i x ∈ Icc 0 1) (he : ∀ t, |e t| ≤ 1)
    {B₀ Bθ Bh : ℝ} (hBθ : 0 ≤ Bθ)
    (hh₀ : ∀ t, |h₀ t| ≤ B₀) (hθ : ∀ i, |θ i| ≤ Bθ) (hh : ∀ i t, |h i t| ≤ Bh)
    (t x : ℝ) :
    |putRibbonVarianceChart τ window e h₀ θ h φ t x| ≤
      if t < τ then B₀+Bθ else max B₀ Bh := by
  classical
  have hE : |window.indicator e t| ≤ 1 := by
    by_cases ht : t ∈ window <;> simp [indicator,ht,he]
  unfold putRibbonVarianceChart
  by_cases ht : t < τ
  · simp only [ht,ite_true]
    by_cases hx : ∃ i, φ i x ≠ 0
    · obtain ⟨i,hi⟩ := hx
      rw [sum_putRibbon_profile_eq_single hD θ hi]
      have hw := hφ i x
      have hNonneg := (abs_nonneg (θ i)).trans (hθ i)
      refine (abs_add_le _ _).trans (add_le_add (hh₀ t) ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg hw.1]
      calc
        _ ≤ 1*(Bθ*1) := mul_le_mul hE
          (mul_le_mul (hθ i) hw.2 hw.1 hNonneg) (mul_nonneg (abs_nonneg _) hw.1) zero_le_one
        _ = _ := by simp
    · push Not at hx
      simpa [hx] using (hh₀ t).trans (le_add_of_nonneg_right hBθ)
  · simp only [ht,ite_false]
    by_cases hx : ∃ i, φ i x ≠ 0
    · obtain ⟨i,hi⟩ := hx
      rw [sum_putRibbon_profile_eq_single hD (fun j => h j t-h₀ t) hi,
        show h₀ t+(h i t-h₀ t)*φ i x = (1-φ i x)*h₀ t+φ i x*h i t by ring]
      have hφ' := hφ i x
      have hZero : 0 ≤ 1-φ i x := sub_nonneg.mpr hφ'.2
      rw [show max B₀ Bh = (1-φ i x)*max B₀ Bh+φ i x*max B₀ Bh by ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg hZero,abs_of_nonneg hφ'.1]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hh₀ t).trans (le_max_left _ _)) hZero)
        (mul_le_mul_of_nonneg_left ((hh i t).trans (le_max_right _ _)) hφ'.1)
    · push Not at hx
      simpa [hx] using (hh₀ t).trans (le_max_left _ Bh)

/-- The uniform parameter budget keeps the relative variance chart
strictly positive before and after the premium date. -/
theorem putRibbonVarianceChart_one_add_lower {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (hD : Pairwise (fun i j => Disjoint (tsupport (φ i)) (tsupport (φ j))))
    (hφ : ∀ i x, φ i x ∈ Icc 0 1) (he : ∀ t, |e t| ≤ 1)
    {B₀ Bθ Bh : ℝ} (hBθ : 0 ≤ Bθ) (hh₀ : ∀ t, |h₀ t| ≤ B₀)
    (hθ : ∀ i, |θ i| ≤ Bθ) (hh : ∀ i t, |h i t| ≤ Bh)
    (hPre : B₀+Bθ < 1) (hPost : Bh < 1) (t x : ℝ) :
    0 < 1+putRibbonVarianceChart τ window e h₀ θ h φ t x := by
  have hB := abs_putRibbonVarianceChart_le τ window e h₀ θ h φ hD hφ he hBθ hh₀ hθ hh t x
  have hB' : |putRibbonVarianceChart τ window e h₀ θ h φ t x| < 1 := by
    apply hB.trans_lt
    split
    · exact hPre
    · exact max_lt_iff.mpr ⟨by linarith,hPost⟩
  linarith [(abs_lt.mp hB').1]

/-- The chart requires spatial smoothness only, so measurable time
directions are admitted at every spatial derivative order. -/
theorem contDiff_putRibbonVarianceChart_space {I : Type*} [Fintype I]
    (τ : ℝ) (window : Set ℝ) (e h₀ : ℝ → ℝ) (θ : I → ℝ) (h : I → ℝ → ℝ)
    (φ : I → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (t : ℝ) :
    ContDiff ℝ ∞ (putRibbonVarianceChart τ window e h₀ θ h φ t) := by
  unfold putRibbonVarianceChart
  by_cases ht : t < τ
  · simp only [ht,ite_true]
    exact contDiff_const.add (contDiff_const.mul
      (ContDiff.sum fun i _ => contDiff_const.mul (hφ i)))
  · simp only [ht,ite_false]
    exact contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (hφ i))

/-- The ATM line is held fixed by solving its short-window block.
The compensation keeps the square-root order of the forcing. -/
theorem exists_putRibbon_atm_compensator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (f : E) {M δ : ℝ}
    (hK : ‖K‖ ≤ 1/2) (hf : ‖f‖ ≤ M*Real.sqrt δ) :
    ∃ h : E, (ContinuousLinearMap.id ℝ E+K) h+f = 0 ∧
      ‖h‖ ≤ 2*M*Real.sqrt δ ∧
      ∀ g : E, (ContinuousLinearMap.id ℝ E+K) g+f = 0 → g = h := by
  let J := ContinuousLinearMap.id ℝ E+K
  have hJ : ‖ContinuousLinearMap.id ℝ E -
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap.comp J‖ ≤ 1/2 := by
    simpa [J, sub_add_eq_sub_sub] using hK
  obtain ⟨hinv,hB⟩ := isInvertible_and_norm_inverse_le_of_preconditioned_half J
    (ContinuousLinearEquiv.refl ℝ E) (B := 1) (by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)) hJ
  let h := J.inverse (-f)
  have he : J h = -f := hinv.self_apply_inverse _
  refine ⟨h,by rw [he,neg_add_cancel],?_ ,fun g hg => ?_⟩
  · exact (J.inverse.le_opNorm _).trans <| by
      rw [norm_neg, mul_assoc]
      exact (mul_le_mul hB hf (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · apply hinv.injective
    rw [he]
    exact eq_neg_of_add_eq_zero_left hg

/-- The initial premium column retains its diagonal contribution
after ATM compensation. The density variation and the compensation
each contribute a window-length factor times their square-root bound. -/
theorem abs_putRibbon_premium_diff_sub_diagonal_le
    {a b K B Q D A : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hQ : 0 ≤ Q)
    (β q r h e : ℝ → ℝ) (ε : ℝ)
    (hβ : ∀ᵐ t ∂volume.restrict (Ioc a b), |β t| ≤ B)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc a b), |q t| ≤ Q)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), |r t| ≤ D*Real.sqrt (b-a))
    (hh : ∀ᵐ t ∂volume.restrict (Ioc a b), |h t| ≤ A*Real.sqrt (b-a))
    (hMain : IntervalIntegrable (fun t => β t*(ε*e t*q t)) volume a b)
    (hErr : IntervalIntegrable (fun t => β t*(q t*h t+r t)) volume a b) :
    |K/2*(∫ t in a..b, β t*(ε*e t*q t+q t*h t+r t)) -
      K/2*(∫ t in a..b, β t*(ε*e t*q t))| ≤
        K/2*B*(Q*A+D)*(b-a)*Real.sqrt (b-a) := by
  have hSplit : (∫ t in a..b, β t*(ε*e t*q t+q t*h t+r t)) =
      (∫ t in a..b, β t*(ε*e t*q t)) + (∫ t in a..b, β t*(q t*h t+r t)) := by
    calc
      _ = ∫ t in a..b, β t*(ε*e t*q t)+β t*(q t*h t+r t) :=
        intervalIntegral.integral_congr (fun _ _ => by ring)
      _ = _ := intervalIntegral.integral_add hMain hErr
  rw [hSplit,
    show K/2*((∫ t in a..b, β t*(ε*e t*q t)) + (∫ t in a..b, β t*(q t*h t+r t))) -
      K/2*(∫ t in a..b, β t*(ε*e t*q t)) = K/2*(∫ t in a..b, β t*(q t*h t+r t)) by ring,
    abs_mul, abs_of_nonneg (div_nonneg hK (by norm_num)), intervalIntegral.integral_of_le hab]
  let M := B*(Q*A+D)*Real.sqrt (b-a)
  have hDom : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖β t*(q t*h t+r t)‖ ≤ M := by
    filter_upwards [hβ,hq,hr,hh] with t hβt hqt hrt hht
    rw [Real.norm_eq_abs, abs_mul]
    have hqht := mul_le_mul hqt hht (abs_nonneg _) hQ
    have hsum : |q t*h t+r t| ≤ Q*(A*Real.sqrt (b-a))+D*Real.sqrt (b-a) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add hqht hrt
    exact (mul_le_mul hβt hsum (abs_nonneg _) hB).trans_eq (by dsimp only [M]; ring)
  have hAbs : |∫ t in Ioc a b, β t*(q t*h t+r t)| ≤
        ∫ t in Ioc a b, |β t*(q t*h t+r t)| := abs_integral_le_integral_abs
  rw [show K/2*B*(Q*A+D)*(b-a)*Real.sqrt (b-a) =
    (K/2)*(B*(Q*A+D)*(b-a)*Real.sqrt (b-a)) by ring]
  refine mul_le_mul_of_nonneg_left (hAbs.trans ?_) (div_nonneg hK (by norm_num : 0 ≤ (2 : ℝ)))
  have hE := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hErr).norm
  have hBound := integral_mono_ae hE (integrable_const M) (by
    filter_upwards [hDom] with t ht
    simpa only [Real.norm_eq_abs] using ht)
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] at hBound
  exact hBound.trans_eq (by dsimp only [M]; ring)

/-- The early ATM solve and the compensated wing premium block are
followed by the causal late block. Under the market derivative budgets
this yields the quantitative C¹,¹ inverse on the radius in §33.2. -/
theorem exists_C11_putRibbonMarketInverse_of_blocks
    {E P L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    (Q : (E × P) × L → (E × P) × L)
    (DQ : (E × P) × L → ((E × P) × L) →L[ℝ] ((E × P) × L))
    (A : E ≃L[ℝ] E) (B : P →L[ℝ] E) (C : E →L[ℝ] P) (D : P →L[ℝ] P)
    (S : P ≃L[ℝ] P) (hS : ∀ y, D y-C (A.symm (B y)) = S y)
    (coupling : (E × P) →L[ℝ] L) (K : L →L[ℝ] L) (hK : (1+K).IsInvertible)
    (hJ : DQ 0 = mixedMarketBlock (mixedMarketBlock A B C D) 0 coupling (1+K))
    {r M H : ℝ} (hr : 0 < r) (hM : 0 < M) (hH : 0 ≤ H)
    (hBound : ‖(DQ 0).inverse‖ ≤ M) (hSmall : M*H*r ≤ 1/2)
    (hD : ∀ x ∈ closedBall 0 r, HasFDerivAt Q (DQ x) x)
    (hMod : ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r, ‖DQ x-DQ y‖ ≤ H*‖x-y‖) :
    let U := ball (0 : (E × P) × L) (r/(2*M))
    ∃ inv : (E × P) × L → (E × P) × L, ∃ Dinv : (E × P) × L → ((E × P) × L) →L[ℝ] ((E × P) × L),
      (∀ y ∈ U, inv y ∈ closedBall 0 r ∧ Q (inv y)-Q 0 = y ∧
        HasFDerivAt inv (Dinv y) y ∧ ‖inv y‖ ≤ 2*M*‖y‖) ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖Dinv y-Dinv z‖ ≤ 8*M^3*H*‖y-z‖ := by
  obtain ⟨T,hT⟩ := hK
  let E₀ := mixedMarketBlockEquiv A B C D S hS
  let J := mixedMarketBlockEquiv E₀ 0 coupling (1+K) T (fun y => by
    rw [zero_apply, map_zero, map_zero, sub_zero, ← hT]
    rfl)
  have hJ₀ : (J : ((E × P) × L) →L[ℝ] ((E × P) × L)) = DQ 0 := hJ.symm
  have hInv : ‖(J.symm : ((E × P) × L) →L[ℝ] ((E × P) × L))‖ ≤ M := by
    rwa [← hJ₀,ContinuousLinearMap.inverse_equiv] at hBound
  have hI : (J.symm : ((E × P) × L) →L[ℝ] ((E × P) × L)).comp (DQ 0) =
      ContinuousLinearMap.id ℝ ((E × P) × L) := by
    rw [← hJ₀]
    apply ContinuousLinearMap.ext
    intro x
    exact J.symm_apply_apply x
  refine exists_preconditioned_inverse_C11 Q DQ J hr hM hH hInv hD (fun x hx => ?_) hMod
  rw [← hI, ← ContinuousLinearMap.comp_sub]
  calc
    _ ≤ ‖(J.symm : ((E × P) × L) →L[ℝ] ((E × P) × L))‖ * ‖DQ 0-DQ x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * (H*r) := by
      apply mul_le_mul hInv _ (norm_nonneg _) hM.le
      have h0 : (0 : (E × P) × L) ∈ closedBall 0 r := mem_closedBall_self hr.le
      have hnorm : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      exact (hMod 0 h0 x hx).trans (by simpa using mul_le_mul_of_nonneg_left hnorm hH)
    _ = M*H*r := by ring
    _ ≤ _ := hSmall

/-- Subtract the market and portfolio Taylor expansions at the same
physical state. Their quadratic budgets add through the measured
market derivative of the portfolio. -/
theorem abs_putRibbon_calibrated_payoff_remainder_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E ≃L[ℝ] F) (P : E →L[ℝ] ℝ)
    (market : E → F) (payoff : E → ℝ) {x : E} {y : F}
    {B H Hpay : ℝ} (hH : 0 ≤ H) (hHp : 0 ≤ Hpay)
    (hFit : market x-market 0 = y) (hX : ‖x‖ ≤ 2*B*‖y‖)
    (hMarket : ‖market x-market 0-J x‖ ≤ (H/2)*‖x‖^2)
    (hPay : |payoff x-payoff 0-P x| ≤ (Hpay/2)*‖x‖^2) :
    let R := P.comp (J.symm : F →L[ℝ] E)
    |payoff x-payoff 0-R y| ≤ (Hpay+‖R‖*H)*(2*B)^2*‖y‖^2/2 := by
  intro R
  have hCoinc : R (J x) = P x := by
    change P (J.symm (J x)) = _
    rw [J.symm_apply_apply]
  have hId : payoff x-payoff 0-R y =
      (payoff x-payoff 0-P x)-R (market x-market 0-J x) := by
    rw [hFit,map_sub,hCoinc]
    ring
  rw [hId]
  calc
    _ ≤ |payoff x-payoff 0-P x| + |R (market x-market 0-J x)| := abs_sub _ _
    _ ≤ (Hpay/2)*‖x‖^2 + ‖R‖*((H/2)*‖x‖^2) := by
      refine add_le_add hPay ?_
      rw [← Real.norm_eq_abs]
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hMarket (norm_nonneg _))
    _ = ((Hpay+‖R‖*H)/2)*‖x‖^2 := by ring
    _ ≤ ((Hpay+‖R‖*H)/2)*(2*B*‖y‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX 2) (by positivity)
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
