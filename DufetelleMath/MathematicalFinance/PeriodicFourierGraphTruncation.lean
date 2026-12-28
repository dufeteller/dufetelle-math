/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fourier truncation on the spatial jets and the actual parabolic graph. -/

open MeasureTheory Set Filter LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff ENNReal Topology

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev MeasureOf (x y : ℝ) := (cellMeasure x).prod (cellMeasure y)
private abbrev R₂ (x y : ℝ) := PeriodicRectangleL2 x y
private abbrev H (x y : ℝ) (s : ℕ) := periodicSobolevHn x y s
private abbrev Freq := Fin 2 → ℤ

/-- Take the real part of a partial Fourier expansion of a real field. -/
def periodicRectangleFourierTruncation {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (S : Finset Freq) :
    R₂ x y →L[ℝ] R₂ x y :=
  (Complex.reCLM.compLpL 2 (MeasureOf x y)).comp
    (((LSV.hilbertPartialSum (rectangleFourierBasis hx hy) S).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 (MeasureOf x y)))

theorem norm_periodicRectangleFourierTruncation_apply_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (S : Finset Freq) (u : R₂ x y) : ‖periodicRectangleFourierTruncation hx hy S u‖ ≤ ‖u‖ := by
  let μ := MeasureOf x y
  let C := Complex.ofRealCLM.compLpL 2 μ
  let R := Complex.reCLM.compLpL 2 μ
  let B := LSV.hilbertPartialSum (rectangleFourierBasis hx hy) S
  have hC : ‖C‖ ≤ 1 := by
    simpa only [Complex.ofRealCLM_norm] using Complex.ofRealCLM.norm_compLpL_le (p := 2) (μ := μ)
  have hR : ‖R‖ ≤ 1 := by
    simpa only [Complex.reCLM_norm] using Complex.reCLM.norm_compLpL_le (p := 2) (μ := μ)
  change ‖R (B (C u))‖ ≤ ‖u‖
  calc
    _ ≤ ‖B (C u)‖ := by simpa only [one_mul] using R.le_of_opNorm_le hR (B (C u))
    _ ≤ ‖C u‖ := LSV.norm_hilbertPartialSum_le (rectangleFourierBasis hx hy) S (C u)
    _ ≤ _ := by simpa only [one_mul] using C.le_of_opNorm_le hC u

private def truncationJet {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :
    H x y s →L[ℝ] (PeriodicDerivativeIndex s → R₂ x y) :=
  ContinuousLinearMap.pi fun i => (periodicRectangleFourierTruncation hx hy S).comp
    ((ContinuousLinearMap.proj i).comp (H x y s).subtypeL)

set_option maxHeartbeats 1500000 in
private theorem truncationJet_eq_smoothJet {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq)
    (u : H x y s) :
    let C := Complex.ofRealCLM.compLpL 2 (MeasureOf x y)
    let B := rectangleFourierBasis hx hy
    let i₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
    let c (n : Freq) := ⟪B n, C (u.val i₀)⟫_ℂ
    let p (z : ℝ × ℝ) := (rectanglePolynomial x y S c z).re
    let φ : smoothPeriodicFunctions x y := ⟨p, rectanglePolynomial_real_smooth_periodic hx hy S c⟩
    truncationJet hx hy s S u = smoothPeriodicHigherSobolevJet x y s φ := by
  let μ := MeasureOf x y
  let C := Complex.ofRealCLM.compLpL 2 μ
  let B := rectangleFourierBasis hx hy
  let i₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
  let c (n : Freq) := ⟪B n, C (u.val i₀)⟫_ℂ
  let p (z : ℝ × ℝ) := (rectanglePolynomial x y S c z).re
  let φ : smoothPeriodicFunctions x y := ⟨p, rectanglePolynomial_real_smooth_periodic hx hy S c⟩
  have he (i : PeriodicDerivativeIndex s) :
      truncationJet hx hy s S u i = smoothPeriodicHigherSobolevJet x y s φ i := by
    apply Lp.ext
    have hc (n : Freq) : ⟪B n, C (u.val i)⟫_ℂ =
        rectangleDerivativeMultiplier x (n 0)^i.val.1.val *
          (rectangleDerivativeMultiplier y (n 1)^i.val.2.val * c n) :=
      periodicSobolevHn_fourier_tests hx hy s u i n
    have h := rectangle_real_projection_represents_polynomial hx hy S (C (u.val i))
    change (truncationJet hx hy s S u i : ℝ × ℝ → ℝ) =ᵐ[μ]
        (fun z => (rectanglePolynomial x y S (fun n => ⟪B n, C (u.val i)⟫_ℂ) z).re) at h
    rw [show (fun n => ⟪B n, C (u.val i)⟫_ℂ) = _ from funext hc] at h
    refine h.trans ?_
    rw [← rectanglePolynomial_real_mixedPartial hx hy S c (i.val.1.val, i.val.2.val)]
    exact (smoothPeriodicHigherSobolevJet_coe x y s φ i).symm
  exact funext he

private theorem truncationJet_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq)
    (u : H x y s) : truncationJet hx hy s S u ∈ H x y s := by
  rw [truncationJet_eq_smoothJet hx hy s S u]
  exact subset_closure (LinearMap.mem_range_self _ _)

/-- Truncating each derivative coordinate stays in the same closed Sobolev graph. -/
def periodicSobolevFourierTruncation {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :
    H x y s →L[ℝ] H x y s :=
  (truncationJet hx hy s S).codRestrict _ (truncationJet_mem hx hy s S)

theorem periodicSobolevFourierTruncation_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) (u : H x y s) (i : PeriodicDerivativeIndex s) :
    (periodicSobolevFourierTruncation hx hy s S u).val i =
      periodicRectangleFourierTruncation hx hy S (u.val i) := rfl

private def extendCoefficients (S : Finset Freq) (c : ↥S → ℂ) (i : Freq) : ℂ :=
  if hi : i ∈ S then c ⟨i, hi⟩ else 0

private def smoothPolynomialOfCoefficients {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (S : Finset Freq) :
    (↥S → ℂ) →ₗ[ℝ] smoothPeriodicFunctions x y where
  toFun c := ⟨fun z => (rectanglePolynomial x y S (extendCoefficients S c) z).re,
    rectanglePolynomial_real_smooth_periodic hx hy S (extendCoefficients S c)⟩
  map_add' c d := by
    apply Subtype.ext
    funext z
    have he (i : Freq) : extendCoefficients S (c+d) i = extendCoefficients S c i + extendCoefficients S d i := by
      by_cases h : i ∈ S <;> simp [extendCoefficients, h]
    simp only [rectanglePolynomial, he, add_mul, Finset.sum_add_distrib, Complex.add_re]
    rfl
  map_smul' r c := by
    apply Subtype.ext
    funext z
    have he (i : Freq) : extendCoefficients S (r • c) i = r • extendCoefficients S c i := by
      by_cases h : i ∈ S <;> simp [extendCoefficients, h]
    change (rectanglePolynomial x y S (extendCoefficients S (r • c)) z).re =
      r * (rectanglePolynomial x y S (extendCoefficients S c) z).re
    simp only [rectanglePolynomial, he, smul_mul_assoc, ← Finset.smul_sum]
    exact Complex.smul_re r _

/-- Real finite Fourier synthesis into the full periodic Sobolev jet. -/
def periodicSobolevFourierSynthesis {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :
    (↥S → ℂ) →L[ℝ] H x y s :=
  ((smoothPeriodicHigherSobolevLinearMap x y s).comp (smoothPolynomialOfCoefficients hx hy S)).toContinuousLinearMap

set_option maxHeartbeats 1100000 in
/-- Every derivative coordinate of the synthesis is the real part of
the polynomial with the corresponding Fourier multiplier. -/
theorem periodicSobolevFourierSynthesis_coordinate_ae {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) (c : ↥S → ℂ) (i : PeriodicDerivativeIndex s) :
    (periodicSobolevFourierSynthesis hx hy s S c).val i =ᵐ[MeasureOf x y]
      fun z => (rectanglePolynomial x y S
        (fun n => rectangleDerivativeMultiplier x (n 0)^(i.val.1 : ℕ) *
          (rectangleDerivativeMultiplier y (n 1)^(i.val.2 : ℕ) * extendCoefficients S c n)) z).re := by
  have h := smoothPeriodicHigherSobolevJet_coe x y s (smoothPolynomialOfCoefficients hx hy S c) i
  change (periodicSobolevFourierSynthesis hx hy s S c).val i =ᵐ[MeasureOf x y]
    mixedPartial (i.val.1.val,i.val.2.val)
      (fun z => (rectanglePolynomial x y S (extendCoefficients S c) z).re) at h
  rw [rectanglePolynomial_real_mixedPartial hx hy] at h
  exact h

/-- The finite Sobolev synthesis has the corresponding finite Fourier
sum in each real jet coordinate. -/
theorem periodicSobolevFourierSynthesis_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) (c : ↥S → ℂ) (i : PeriodicDerivativeIndex s) :
    (periodicSobolevFourierSynthesis hx hy s S c).val i =
      (Complex.reCLM.compLpL 2 (MeasureOf x y))
        (∑ n ∈ S, (rectangleDerivativeMultiplier x (n 0)^(i.val.1 : ℕ) *
          (rectangleDerivativeMultiplier y (n 1)^(i.val.2 : ℕ) * extendCoefficients S c n)) •
            rectangleFourierBasis hx hy n) :=
  Lp.ext ((periodicSobolevFourierSynthesis_coordinate_ae hx hy s S c i).trans
    (rectangle_real_modes_represent_polynomial hx hy S _).symm)

/-- The selected real Fourier polynomials form a finite-dimensional trial space. -/
def periodicSobolevFourierTrial {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :
    Submodule ℝ (H x y s) :=
  ((smoothPeriodicHigherSobolevLinearMap x y s).comp (smoothPolynomialOfCoefficients hx hy S)).range

instance finiteDimensional_periodicSobolevFourierTrial {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) : FiniteDimensional ℝ (periodicSobolevFourierTrial hx hy s S) :=
  LinearMap.finiteDimensional_range _

/-- The spatial projection lands in the trial space of the selected modes. -/
theorem periodicSobolevFourierTruncation_mem_trial {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (S : Finset Freq) (u : H x y s) :
    periodicSobolevFourierTruncation hx hy s S u ∈ periodicSobolevFourierTrial hx hy s S := by
  let C := Complex.ofRealCLM.compLpL 2 (MeasureOf x y)
  let B := rectangleFourierBasis hx hy
  let i₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
  let c (n : Freq) := ⟪B n, C (u.val i₀)⟫_ℂ
  let c' (n : ↥S) := c n.val
  let φ : smoothPeriodicFunctions x y := ⟨fun z => (rectanglePolynomial x y S c z).re,
    rectanglePolynomial_real_smooth_periodic hx hy S c⟩
  refine ⟨c', ?_⟩
  have he : smoothPolynomialOfCoefficients hx hy S c' = φ := by
    apply Subtype.ext
    funext z
    change (rectanglePolynomial x y S (extendCoefficients S c') z).re =
      (rectanglePolynomial x y S c z).re
    unfold rectanglePolynomial
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [extendCoefficients, hi, c']
  apply Subtype.ext
  change smoothPeriodicHigherSobolevJet x y s (smoothPolynomialOfCoefficients hx hy S c') =
    truncationJet hx hy s S u
  rw [he]
  exact (truncationJet_eq_smoothJet hx hy s S u).symm

/-- The original Sobolev graph norm does not increase under truncation. -/
theorem norm_periodicSobolevFourierTruncation_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :
    ‖periodicSobolevFourierTruncation hx hy s S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
  change ‖(periodicSobolevFourierTruncation hx hy s S u).val i‖ ≤ ‖u‖
  rw [periodicSobolevFourierTruncation_coordinate]
  exact (norm_periodicRectangleFourierTruncation_apply_le hx hy S _).trans (norm_le_pi_norm u.val i)

theorem periodicSobolevFourierTruncation_commutes_restrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) :
    (periodicSobolevHnRestrict x y hrs).comp (periodicSobolevFourierTruncation hx hy s S) =
      (periodicSobolevFourierTruncation hx hy r S).comp (periodicSobolevHnRestrict x y hrs) := by
  ext u : 1
  apply Subtype.ext
  funext i
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The same Fourier modes are kept in both Bochner coordinates. The
zero-trace graph condition is preserved. -/
def periodicHigherEnergyGraphFourierTruncation {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (T : ℝ) (s : ℕ) (S : Finset Freq) :
    periodicHigherEnergyGraph x y T s →L[ℝ] periodicHigherEnergyGraph x y T s := by
  let _ : CompleteSpace (H x y s) := completeSpace_periodicSobolevHn x y s
  let J := periodicSobolevHnRestrict x y (Nat.le_add_right s 2)
  exact Analysis.zeroTraceTimeGraphMap (μ := volume.restrict (Ioc 0 T)) J J 0
    (periodicSobolevFourierTruncation hx hy (s+2) S) (periodicSobolevFourierTruncation hx hy s S)
    (periodicSobolevFourierTruncation_commutes_restrict hx hy (Nat.le_add_right s 2) S)

private theorem rectangle_real_complex_roundtrip (x y : ℝ) (u : R₂ x y) :
    Complex.reCLM.compLpL 2 (MeasureOf x y) (Complex.ofRealCLM.compLpL 2 (MeasureOf x y) u) = u := by
  let C := Complex.ofRealCLM.compLpL 2 (MeasureOf x y)
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (C u), Complex.ofRealCLM.coeFn_compLpL u] with z hr hc
  rw [hr, hc]
  exact Complex.ofReal_re (u z)

/-- The Sobolev truncations converge in the original graph norm along any
exhaustion of the frequency set. -/
theorem tendsto_periodicSobolevFourierTruncation {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ)
    (S : ℕ → Finset Freq) (hS : Tendsto S atTop atTop) (u : H x y s) :
    Tendsto (fun n => periodicSobolevFourierTruncation hx hy s (S n) u) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  let C := Complex.ofRealCLM.compLpL 2 (MeasureOf x y)
  let R := Complex.reCLM.compLpL 2 (MeasureOf x y)
  have h := (R.continuous.tendsto (C (u.val i))).comp
    (LSV.tendsto_hilbertPartialSum (rectangleFourierBasis hx hy) S hS (C (u.val i)))
  change Tendsto (fun n => R (LSV.hilbertPartialSum (rectangleFourierBasis hx hy) (S n) (C (u.val i))))
    atTop (𝓝 (R (C (u.val i)))) at h
  rw [show R (C (u.val i)) = u.val i from rectangle_real_complex_roundtrip x y _] at h
  exact h

private theorem tendsto_compLpL_of_pointwise_contractions {α A : Type*} [MeasurableSpace α]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {μ : Measure α}
    (P : ℕ → A →L[ℝ] A) (hP : ∀ n, ‖P n‖ ≤ 1)
    (h : ∀ u, Tendsto (fun n => P n u) atTop (𝓝 u)) (u : Lp A 2 μ) :
    Tendsto (fun n => (P n).compLpL 2 μ u) atTop (𝓝 u) := by
  let U (n : ℕ) := (P n).compLpL 2 μ u
  let f (n : ℕ) (t : α) := ‖P n (u t) - u t‖^2
  have hnorm (v : Lp A 2 μ) : ‖v‖^2 = ∫ t, ‖v t‖^2 ∂μ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h2inv : ((2 : ℝ≥0∞).toReal)⁻¹ = 1/2 := by norm_num
    have he : (fun t => ‖v t‖ ^ (2 : ℝ≥0∞).toReal) = fun t => ‖v t‖^2 := by
      funext t
      simp only [h2, Real.rpow_two]
    have hf := lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by simp) (by simp) (Lp.aestronglyMeasurable v)
    rw [he, h2inv, ← Real.sqrt_eq_rpow] at hf
    rw [Lp.norm_def, toReal_eLpNorm, hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hs (n : ℕ) : ‖U n-u‖^2 = ∫ t, f n t ∂μ := by
    rw [hnorm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) u, (P n).coeFn_compLpL u] with t ht hnt
    change U n t = _ at hnt
    change (U n - u) t = U n t - u t at ht
    rw [ht, hnt]
  have hl : Tendsto (fun n => ‖U n-u‖^2) atTop (𝓝 0) := by
    simp_rw [hs]
    rw [← integral_zero (α := α) (G := ℝ) (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun t => 4*‖u t‖^2)
    · intro n
      exact (((P n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
        (Lp.aestronglyMeasurable u)).norm.pow 2
    · exact ((Lp.memLp u).integrable_norm_pow (p := 2) (by decide)).const_mul 4
    · intro n
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hpt : ‖P n (u t)‖ ≤ ‖u t‖ := by simpa only [one_mul] using (P n).le_of_opNorm_le (hP n) (u t)
      have hb := (norm_sub_le (P n (u t)) (u t)).trans (add_le_add_left hpt _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
    · refine ae_of_all _ fun t => ?_
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((h (u t)).sub_const (u t)).norm.pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The spatial Fourier truncations converge in the full time graph, with
the value and weak time derivative taken in their respective orders. -/
theorem tendsto_periodicHigherEnergyGraphFourierTruncation {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (T : ℝ) (s : ℕ) (S : ℕ → Finset Freq) (hS : Tendsto S atTop atTop)
    (u : periodicHigherEnergyGraph x y T s) :
    Tendsto (fun n => periodicHigherEnergyGraphFourierTruncation hx hy T s (S n) u) atTop (𝓝 u) := by
  let μ := volume.restrict (Ioc 0 T)
  let P (s : ℕ) (n : ℕ) := periodicSobolevFourierTruncation hx hy s (S n)
  have hP (s : ℕ) : ∀ n, ‖P s n‖ ≤ 1 := fun n => norm_periodicSobolevFourierTruncation_le hx hy s (S n)
  have hp (s : ℕ) (v : Lp (H x y s) 2 μ) := tendsto_compLpL_of_pointwise_contractions (P s) (hP s)
    (tendsto_periodicSobolevFourierTruncation hx hy s S hS) v
  apply tendsto_subtype_rng.mpr
  exact (hp (s+2) u.val.1).prodMk_nhds (hp s u.val.2)

/-- The symmetric rectangular cutoff in the two frequency coordinates. -/
def periodicFrequencyBox (N : ℕ) : Finset Freq :=
  let B := Finset.Icc (-(N : ℤ)) (N : ℤ)
  (B.product B).image fun p => ![p.1, p.2]

theorem mem_periodicFrequencyBox {N : ℕ} {i : Freq} : i ∈ periodicFrequencyBox N ↔
    (i 0).natAbs ≤ N ∧ (i 1).natAbs ≤ N := by
  have h (a : ℤ) : a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ a.natAbs ≤ N := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : a.natAbs ≤ N ↔ _)
  constructor
  · intro hi
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
    have hprod := Finset.mem_product.mp hab
    exact ⟨(h a).mp hprod.1, (h b).mp hprod.2⟩
  · rintro ⟨ha, hb⟩
    apply Finset.mem_image.mpr
    refine ⟨(i 0, i 1), Finset.mem_product.mpr ⟨(h _).mpr ha, (h _).mpr hb⟩, ?_⟩
    funext j
    fin_cases j <;> rfl

/-- Every finite collection of frequencies is eventually retained. -/
theorem tendsto_periodicFrequencyBox : Tendsto periodicFrequencyBox atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  let w (i : Freq) := max (i 0).natAbs (i 1).natAbs
  filter_upwards [eventually_ge_atTop (S.sup w)] with N hN
  intro i hi
  have h : w i ≤ N := (Finset.le_sup (f := w) hi).trans hN
  exact mem_periodicFrequencyBox.mpr (max_le_iff.mp h)

/-- The actual parabolic graph truncation converges along the rectangular cutoff. -/
theorem tendsto_periodicHigherEnergyGraphFourierBox {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (T : ℝ) (s : ℕ) (u : periodicHigherEnergyGraph x y T s) :
    Tendsto (fun n => periodicHigherEnergyGraphFourierTruncation hx hy T s (periodicFrequencyBox n) u)
      atTop (𝓝 u) :=
  tendsto_periodicHigherEnergyGraphFourierTruncation hx hy T s periodicFrequencyBox tendsto_periodicFrequencyBox u

/-- Enlarging the set of frequencies enlarges the spatial trial space. -/
theorem periodicSobolevFourierTrial_mono {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) {S R : Finset Freq} (hSR : S ⊆ R) :
    periodicSobolevFourierTrial hx hy s S ≤ periodicSobolevFourierTrial hx hy s R := by
  classical
  rintro z ⟨c,rfl⟩
  let d (i : ↥R) := extendCoefficients S c i.val
  refine ⟨d, ?_⟩
  have he : ∀ i, extendCoefficients R d i = extendCoefficients S c i := by
    intro i
    by_cases hi : i ∈ R
    · simp [extendCoefficients, hi, d]
    · have hs : i ∉ S := fun h => hi (hSR h)
      simp [extendCoefficients, hi, hs]
  change smoothPeriodicHigherSobolevLinearMap x y s (smoothPolynomialOfCoefficients hx hy R d) =
    smoothPeriodicHigherSobolevLinearMap x y s (smoothPolynomialOfCoefficients hx hy S c)
  congr 1
  apply Subtype.ext
  funext z
  change (rectanglePolynomial x y R (extendCoefficients R d) z).re =
    (rectanglePolynomial x y S (extendCoefficients S c) z).re
  rw [show extendCoefficients R d = extendCoefficients S c from funext he]
  congr 1
  unfold rectanglePolynomial
  symm
  exact Finset.sum_subset hSR (fun i _ hi => by simp [extendCoefficients,hi])

end
end DufetelleMath.MathematicalFinance
