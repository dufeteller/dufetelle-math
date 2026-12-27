/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTruncation
import DufetelleMath.MathematicalFinance.PeriodicFourierTail

/-! Parseval tail bounds for the actual rectangular Fourier projection. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private theorem hilbertPartialSum_inner {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (S : Finset ι) (u : E) (i : ι) [DecidableEq ι] :
    ⟪b i, hilbertPartialSum b S u⟫_ℂ = if i ∈ S then ⟪b i,u⟫_ℂ else 0 := by
  rw [hilbertPartialSum_apply]
  split_ifs with hi
  · exact b.orthonormal.inner_right_sum (fun n => ⟪b n,u⟫_ℂ) hi
  · rw [inner_sum]
    apply Finset.sum_eq_zero
    intro n hn
    rw [inner_smul_right, b.orthonormal.inner_eq_zero (ne_of_mem_of_not_mem hn hi).symm, mul_zero]

private theorem ennreal_norm_sq_sub_hilbertPartialSum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E) (S : Finset ι) (u : E) [DecidableEq ι] :
    ENNReal.ofReal (‖u - hilbertPartialSum b S u‖^2) =
      ∑' i, if i ∈ S then 0 else ENNReal.ofReal (‖⟪b i,u⟫_ℂ‖^2) := by
  let w := u - hilbertPartialSum b S u
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr w)
  simp only [h2, Real.rpow_two, LinearIsometryEquiv.norm_map, HilbertBasis.repr_apply_apply] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  apply tsum_congr
  intro i
  rw [show ⟪b i, w⟫_ℂ = ⟪b i,u⟫_ℂ - ⟪b i,hilbertPartialSum b S u⟫_ℂ from inner_sub_right _ _ _,
    hilbertPartialSum_inner]
  split_ifs <;> simp

private abbrev μ := (cellMeasure 1).prod (cellMeasure 1)
private abbrev Freq := Fin 2 → ℤ
private abbrev C := Complex.ofRealCLM.compLpL 2 μ
private abbrev R := Complex.reCLM.compLpL 2 μ
private abbrev B := rectangleFourierBasis (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one
private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev i₀ (s : ℕ) : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩

/-- Squared Fourier amplitudes of the value coordinate of the original jet. -/
def periodicUnitSobolevFourierAmplitudeSq {s : ℕ} (u : H s) (i : Freq) : ℝ≥0∞ :=
  ENNReal.ofReal (‖⟪B i, C (u.val (i₀ s))⟫_ℂ‖^2)

private theorem rectangle_real_roundtrip (u : PeriodicRectangleL2 1 1) : R (C u) = u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (C u), Complex.ofRealCLM.coeFn_compLpL u] with z hr hc
  rw [hr, hc]
  exact Complex.ofReal_re (u z)

private theorem ennreal_sq_coefficient_le {s : ℕ} (u : H s) (i : PeriodicDerivativeIndex s) (n : Freq) :
    ENNReal.ofReal (‖⟪B n,C (u.val i)⟫_ℂ‖^2) ≤
      ENNReal.ofReal (periodicUnitFourierWeight n ^ s) * periodicUnitSobolevFourierAmplitudeSq u n := by
  let a := ‖rectangleDerivativeMultiplier 1 (n 0)‖^2
  let b := ‖rectangleDerivativeMultiplier 1 (n 1)‖^2
  let w := periodicUnitFourierWeight n
  have hab : 0 ≤ a ∧ 0 ≤ b := ⟨sq_nonneg _, sq_nonneg _⟩
  have wdef : w = 1 + a + b := rfl
  have hw : 1 ≤ w := by rw [wdef]; linarith [hab.1, hab.2]
  have hwpos : 0 ≤ w := zero_le_one.trans hw
  have ha : a ≤ w := by rw [wdef]; linarith [hab.2]
  have hb : b ≤ w := by rw [wdef]; linarith [hab.1]
  have hi : (i.val.1 : ℕ) + (i.val.2 : ℕ) ≤ s := i.prop
  have hpow : a^(i.val.1 : ℕ) * b^(i.val.2 : ℕ) ≤ w^s := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ hab.1 ha i.val.1.val)
      (pow_le_pow_left₀ hab.2 hb i.val.2.val) (pow_nonneg hab.2 _) (pow_nonneg hwpos _)
    rw [← pow_add] at h₁
    exact h₁.trans (pow_le_pow_right₀ hw hi)
  have hc := periodicSobolevHn_fourier_tests (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one s u i n
  change ⟪B n, C (u.val i)⟫_ℂ = _ at hc
  rw [hc, norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [show i.val.1.val*2 = 2*i.val.1.val by omega, show i.val.2.val*2 = 2*i.val.2.val by omega,
    pow_mul, pow_mul, ← mul_assoc]
  rw [periodicUnitSobolevFourierAmplitudeSq, ← ENNReal.ofReal_mul (pow_nonneg hwpos _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))

/-- The spatial projection error in the actual closed Sobolev jet has
its exact spectral cutoff factor under a finite high-order budget. -/
theorem norm_periodicUnitSobolevFourierBox_sub_le {s : ℕ} (u : H s) (N j : ℕ)
    (hfin : (∑' n, ENNReal.ofReal (periodicUnitFourierWeight n^(s+j)) *
      periodicUnitSobolevFourierAmplitudeSq u n) ≠ ⊤) :
    ‖u - periodicSobolevFourierTruncation zero_lt_one zero_lt_one s (periodicFrequencyBox N) u‖ ≤
      (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * Real.sqrt
        ((∑' n, ENNReal.ofReal (periodicUnitFourierWeight n^(s+j)) *
          periodicUnitSobolevFourierAmplitudeSq u n).toReal) := by
  let w := periodicUnitFourierWeight
  let a := periodicUnitSobolevFourierAmplitudeSq u
  let S := periodicFrequencyBox N
  let low := ∑' n, if N < (n 0).natAbs ∨ N < (n 1).natAbs then ENNReal.ofReal (w n^s) * a n else 0
  have hlow : low ≠ ⊤ := by
    have h := periodicUnitFourierTail_sq_le N s j a
    exact ((lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hfin.lt_top)) : low < ⊤).ne
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤
    (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * Real.sqrt
      ((∑' n, ENNReal.ofReal (w n^(s+j)) * a n).toReal))).mpr
  intro i
  let U := C (u.val i)
  let z := U - hilbertPartialSum B S U
  have hiz : ENNReal.ofReal (‖z‖^2) ≤ low := by
    rw [ennreal_norm_sq_sub_hilbertPartialSum B S U]
    apply ENNReal.tsum_le_tsum
    intro n
    have hbox : n ∈ S ↔ ¬ (N < (n 0).natAbs ∨ N < (n 1).natAbs) := by
      rw [mem_periodicFrequencyBox]
      simp only [not_or, not_lt]
    by_cases h : N < (n 0).natAbs ∨ N < (n 1).natAbs
    · have h' : n ∉ S := fun hn => (hbox.mp hn) h
      simp only [h, h', ite_true, ite_false]
      exact ennreal_sq_coefficient_le u i n
    · simp only [h, hbox.mpr h, ite_true, ite_false, le_rfl]
  have hz : ‖z‖ ≤ Real.sqrt low.toReal := by
    have h := ENNReal.toReal_mono hlow hiz
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt h)
  have hR : ‖R‖ ≤ 1 := by
    simpa only [Complex.reCLM_norm] using Complex.reCLM.norm_compLpL_le (p := 2) (μ := μ)
  change ‖(u - periodicSobolevFourierTruncation zero_lt_one zero_lt_one s S u).val i‖ ≤ _
  have hcoord : (u - periodicSobolevFourierTruncation zero_lt_one zero_lt_one s S u).val i = R z := by
    change u.val i - (periodicSobolevFourierTruncation zero_lt_one zero_lt_one s S u).val i = R z
    rw [periodicSobolevFourierTruncation_coordinate, show R z = R U - R (hilbertPartialSum B S U) from map_sub R _ _,
      show R U = u.val i from rectangle_real_roundtrip _]
    rfl
  rw [hcoord]
  have h := R.le_of_opNorm_le hR z
  rw [one_mul] at h
  exact h.trans (hz.trans (periodicUnitFourierTail_sqrt_le N s j a hfin))

private theorem ennreal_norm_sq_eq_fourier_sum (u : RectangleState 1 1) :
    ENNReal.ofReal (‖u‖^2) = ∑' n, ENNReal.ofReal (‖⟪B n,u⟫_ℂ‖^2) := by
  simpa [hilbertPartialSum] using ennreal_norm_sq_sub_hilbertPartialSum B ∅ u

set_option maxHeartbeats 1700000 in
/-- The original high-order graph norm bounds the complete spectral budget. -/
theorem periodicUnitSobolevFourierAmplitudeSq_weighted_sum_le {m : ℕ} (u : H m) :
    (∑' n, ENNReal.ofReal (periodicUnitFourierWeight n^m) * periodicUnitSobolevFourierAmplitudeSq u n) ≤
      ENNReal.ofReal ((3 : ℝ)^(m+1) * ‖u‖^2) := by
  let ix : PeriodicDerivativeIndex m := ⟨(⟨m, by omega⟩, 0), by simp⟩
  let iy : PeriodicDerivativeIndex m := ⟨(0, ⟨m, by omega⟩), by simp⟩
  let U := C (u.val (i₀ m))
  let X := C (u.val ix)
  let Y := C (u.val iy)
  let F (n : Freq) := ENNReal.ofReal (‖⟪B n, U⟫_ℂ‖^2)
  let Fx (n : Freq) := ENNReal.ofReal (‖⟪B n, X⟫_ℂ‖^2)
  let Fy (n : Freq) := ENNReal.ofReal (‖⟪B n, Y⟫_ℂ‖^2)
  have hc : ‖(C : PeriodicRectangleL2 1 1 →L[ℝ] RectangleState 1 1)‖ ≤ 1 := by
    simpa only [Complex.ofRealCLM_norm] using Complex.ofRealCLM.norm_compLpL_le (p := 2) (μ := μ)
  have hnorm (α : PeriodicDerivativeIndex m) : ‖C (u.val α)‖ ≤ ‖u‖ := by
    have h := C.le_of_opNorm_le hc (u.val α)
    rw [one_mul] at h
    exact h.trans (norm_le_pi_norm u.val α)
  have hbound (n : Freq) : ENNReal.ofReal (periodicUnitFourierWeight n^m) * F n ≤
      ENNReal.ofReal ((3 : ℝ)^m) * (F n + Fx n + Fy n) := by
    let x := ‖rectangleDerivativeMultiplier 1 (n 0)‖^2
    let y := ‖rectangleDerivativeMultiplier 1 (n 1)‖^2
    let M := max 1 (max x y)
    have hx : 0 ≤ x := sq_nonneg _
    have hy : 0 ≤ y := sq_nonneg _
    have hm : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    have hw : periodicUnitFourierWeight n ≤ 3*M := by
      change 1+x+y ≤ 3*M
      linarith [le_max_left 1 (max x y), (le_max_left x y).trans (le_max_right 1 (max x y)),
        (le_max_right x y).trans (le_max_right 1 (max x y))]
    have hM : M^m ≤ 1+x^m+y^m := by
      dsimp only [M]
      simp only [max_def]
      split_ifs <;> (try rw [one_pow]) <;> linarith [pow_nonneg hx m, pow_nonneg hy m]
    have hpow : periodicUnitFourierWeight n^m ≤ 3^m*(1+x^m+y^m) := by
      have h := pow_le_pow_left₀ (by unfold periodicUnitFourierWeight; positivity) hw m
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
    have hFx : Fx n = ENNReal.ofReal (x^m * ‖⟪B n,U⟫_ℂ‖^2) := by
      have h := periodicSobolevHn_fourier_tests (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one m u ix n
      change ⟪B n, X⟫_ℂ = rectangleDerivativeMultiplier 1 (n 0)^m *
        (rectangleDerivativeMultiplier 1 (n 1)^(0 : ℕ) * ⟪B n,U⟫_ℂ) at h
      simp only [Fx, h, pow_zero, one_mul, norm_mul, norm_pow, mul_pow, x]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm m 2]
    have hFy : Fy n = ENNReal.ofReal (y^m * ‖⟪B n,U⟫_ℂ‖^2) := by
      have h := periodicSobolevHn_fourier_tests (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one m u iy n
      change ⟪B n,Y⟫_ℂ = rectangleDerivativeMultiplier 1 (n 0)^(0 : ℕ) *
        (rectangleDerivativeMultiplier 1 (n 1)^m * ⟪B n,U⟫_ℂ) at h
      simp only [Fy, h, pow_zero, one_mul, norm_mul, norm_pow, mul_pow, y]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm m 2]
    rw [hFx, hFy]
    simp only [F, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ)^m),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ ‖⟪B n,U⟫_ℂ‖^2)
        (mul_nonneg (pow_nonneg hx _) (sq_nonneg _)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ ‖⟪B n,U⟫_ℂ‖^2 + x^m*‖⟪B n,U⟫_ℂ‖^2)
        (mul_nonneg (pow_nonneg hy _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (by unfold periodicUnitFourierWeight; positivity : 0 ≤ periodicUnitFourierWeight n^m)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖⟪B n,U⟫_ℂ‖)
    nlinarith only [h]
  calc
    _ ≤ ∑' n, ENNReal.ofReal ((3 : ℝ)^m) * (F n + Fx n + Fy n) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal ((3 : ℝ)^m * (‖U‖^2 + ‖X‖^2 + ‖Y‖^2)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add]
      change ENNReal.ofReal ((3 : ℝ)^m) * ((∑' n, F n) + (∑' n, Fx n) + (∑' n, Fy n)) = _
      rw [← ennreal_norm_sq_eq_fourier_sum U, ← ennreal_norm_sq_eq_fourier_sum X,
        ← ennreal_norm_sq_eq_fourier_sum Y]
      rw [← ENNReal.ofReal_add (sq_nonneg ‖U‖) (sq_nonneg ‖X‖),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg ‖Y‖),
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (3 : ℝ)^(m+1) = 3^m*3 from pow_succ 3 m]
      have hu : ‖U‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm (i₀ m)) 2
      have hx : ‖X‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm ix) 2
      have hy : ‖Y‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm iy) 2
      calc
        _ ≤ 3^m * (‖u‖^2+‖u‖^2+‖u‖^2) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hx) hy) (by positivity)
        _ = _ := by ring

/-- Truncating a higher-order field controls the error in the lower-order
jet with the explicit rectangular cutoff factor. -/
theorem norm_periodicUnitSobolevFourierBox_restrict_sub_le {s : ℕ} (N j : ℕ) (u : H (s+j)) :
    let v := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s j) u
    ‖v - periodicSobolevFourierTruncation zero_lt_one zero_lt_one s (periodicFrequencyBox N) v‖ ≤
      (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) *
        (Real.sqrt ((3 : ℝ)^(s+j+1)) * ‖u‖) := by
  intro v
  let w := periodicUnitFourierWeight
  let A := ∑' n, ENNReal.ofReal (w n^(s+j)) * periodicUnitSobolevFourierAmplitudeSq v n
  have ha (n : Freq) : periodicUnitSobolevFourierAmplitudeSq v n = periodicUnitSobolevFourierAmplitudeSq u n := rfl
  have hA : A ≤ ENNReal.ofReal ((3 : ℝ)^(s+j+1) * ‖u‖^2) := by
    simpa only [A, ha] using periodicUnitSobolevFourierAmplitudeSq_weighted_sum_le u
  have hAfin : A ≠ ⊤ := (lt_of_le_of_lt hA ENNReal.ofReal_lt_top).ne
  have htail := norm_periodicUnitSobolevFourierBox_sub_le v N j hAfin
  refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.sqrt_sq (norm_nonneg u)]
  conv_rhs => rw [← Real.sqrt_mul (by positivity : 0 ≤ (3 : ℝ)^(s+j+1))]
  apply Real.sqrt_le_sqrt
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ)^(s+j+1) * ‖u‖^2)] using h

private theorem norm_spatialCutoffRemainder_le {s m : ℕ} (h : s ≤ m) (N : ℕ) :
    let J := periodicSobolevHnRestrict 1 1 h
    let P := periodicSobolevFourierTruncation zero_lt_one zero_lt_one s (periodicFrequencyBox N)
    ‖J - P.comp J‖ ≤ (1 + (2*Real.pi*N)^2)^(-((m-s : ℕ) : ℝ)/2) * Real.sqrt ((3 : ℝ)^(m+1)) := by
  intro J P
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  change ‖J u - P (J u)‖ ≤ _
  exact (norm_periodicUnitSobolevFourierBox_restrict_sub_le N j u).trans_eq (by ring)

private theorem norm_bochnerMap_sub_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F) (u : Lp E 2 μ) {D : ℝ} (hD : ‖A-B‖ ≤ D) :
    ‖A.compLpL 2 μ u - B.compLpL 2 μ u‖ ≤ D * ‖u‖ := by
  have he : A.compLpL 2 μ u - B.compLpL 2 μ u = (A-B).compLpL 2 μ u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (A.compLpL 2 μ u) (B.compLpL 2 μ u),
      A.coeFn_compLpL u, B.coeFn_compLpL u, (A-B).coeFn_compLpL u] with t hs ha hb hc
    rw [hs]
    simp only [Pi.sub_apply, ha, hb, hc, sub_apply]
  rw [he]
  exact ((A-B).compLpL 2 μ).le_of_opNorm_le ((A-B).norm_compLpL_le.trans hD) u

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option backward.isDefEq.respectTransparency false in
/-- The graph error of the rectangular cutoff has the same frequency factor
as the spatial estimates, controlling the value and time derivative together. -/
theorem norm_periodicHigherEnergyGraphFourierBox_restrict_sub_le {T : ℝ} {s : ℕ}
    (N j : ℕ) (u : periodicHigherEnergyGraph 1 1 T (s+j)) :
    let v := periodicHigherEnergyGraphRestrict 1 1 T (Nat.le_add_right s j) u
    ‖v - periodicHigherEnergyGraphFourierTruncation zero_lt_one zero_lt_one T s (periodicFrequencyBox N) v‖ ≤
      (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * Real.sqrt ((3 : ℝ)^(s+j+3)) * ‖u‖ := by
  intro v
  let μ := volume.restrict (Ioc 0 T)
  let D := (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * Real.sqrt ((3 : ℝ)^(s+j+3))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let P (k : ℕ) := periodicSobolevFourierTruncation zero_lt_one zero_lt_one k (periodicFrequencyBox N)
  let J₁ := periodicSobolevHnRestrict 1 1 (show s+2 ≤ s+j+2 by omega)
  let J₂ := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s j)
  have h₁ : ‖J₁ - (P (s+2)).comp J₁‖ ≤ D := by
    have h := norm_spatialCutoffRemainder_le (show s+2 ≤ s+j+2 by omega) N
    have he : s+j+2-(s+2) = j := by omega
    rw [he] at h
    simpa only [P, J₁, D, Nat.add_assoc] using h
  have h₂ : ‖J₂ - (P s).comp J₂‖ ≤ D := by
    have h := norm_spatialCutoffRemainder_le (Nat.le_add_right s j) N
    simp only [Nat.add_sub_cancel_left] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Real.sqrt_le_sqrt
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
  have hb₁ := norm_bochnerMap_sub_le (μ := μ) (E := ↥(H (s+j+2))) (F := ↥(H (s+2))) J₁ ((P (s+2)).comp J₁) u.val.1 h₁
  have hb₂ := norm_bochnerMap_sub_le (μ := μ) (E := ↥(H (s+j))) (F := ↥(H s)) J₂ ((P s).comp J₂) u.val.2 h₂
  let z := periodicHigherEnergyGraphFourierTruncation zero_lt_one zero_lt_one T s (periodicFrequencyBox N) v
  have hcomp (m : ℕ) (u' : Lp (H m) 2 μ) {k l : ℕ}
      (A : H m →L[ℝ] H k) (B' : H k →L[ℝ] H l) :
      B'.compLpL 2 μ (A.compLpL 2 μ u') = (B'.comp A).compLpL 2 μ u' := by
    apply Lp.ext
    filter_upwards [B'.coeFn_compLpL (A.compLpL 2 μ u'), A.coeFn_compLpL u',
      (B'.comp A).coeFn_compLpL u'] with t hb ha hc
    rw [hb, ha, hc]
    rfl
  have hz₁ : z.val.1 = ((P (s+2)).comp J₁).compLpL 2 μ u.val.1 := hcomp _ _ _ _
  have hz₂ : z.val.2 = ((P s).comp J₂).compLpL 2 μ u.val.2 := hcomp _ _ _ _
  change max ‖J₁.compLpL 2 μ u.val.1 - z.val.1‖ ‖J₂.compLpL 2 μ u.val.2 - z.val.2‖ ≤ D * ‖u‖
  rw [hz₁, hz₂, max_le_iff]
  exact ⟨hb₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hD),
    hb₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hD)⟩

end
end DufetelleMath.MathematicalFinance
