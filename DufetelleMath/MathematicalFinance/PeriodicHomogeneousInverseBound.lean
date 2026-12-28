/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHomogeneousSpectral
import Foundations.Analysis.ForcedFourierSource

/-! The explicit homogeneous inverse bound in Fourier Sobolev norms. -/

open MeasureTheory Set intervalIntegral LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private theorem weight_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℕ) :
    (1 + x + y) ^ s ≤ (3 : ℝ) ^ s * (1 + x ^ s + y ^ s) := by
  let m := max 1 (max x y)
  have h1 : (1 : ℝ) ≤ m := le_max_left _ _
  have hxm : x ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hym : y ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ^ s ≤ 1 + x ^ s + y ^ s := by
    rcases le_total (1 : ℝ) (max x y) with h | h
    · dsimp only [m]
      rw [max_eq_right h]
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]
        linarith only [pow_nonneg hx s]
      · rw [max_eq_left hyx]
        linarith only [pow_nonneg hy s]
    · dsimp only [m]
      rw [max_eq_left h, one_pow]
      linarith only [pow_nonneg hx s, pow_nonneg hy s]
  calc
    _ ≤ (3 * m) ^ s := pow_le_pow_left₀ (by positivity) (by linarith only [h1,hxm,hym]) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hm (by positivity)

private theorem norm_complexify {Lx Ly : ℝ} (z : PeriodicRectangleL2 Lx Ly) :
    ‖Complex.ofRealCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly)) z‖ = ‖z‖ := by
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let C := Complex.ofRealCLM.compLpL 2 ν
  have h : ∀ᵐ q ∂ν, ‖C z q‖ = ‖z q‖ := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL z] with q hq
    rw [hq]
    exact Complex.norm_real _
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ eq => eq.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ eq => eq.ge))

set_option maxHeartbeats 1400000 in
/-- Parseval for an integrated derivative of a Sobolev graph field. -/
theorem periodicHigherIntegratedDerivative_parseval {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) (α : PeriodicDerivativeIndex s)
    (u : Lp (periodicSobolevHn Lx Ly s) 2 (volume.restrict (Ioc 0 T))) :
    let c (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier Lx (i 0)
    let d (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier Ly (i 1)
    let m (i : Fin 2 → ℤ) := ‖c i‖ ^ (2 * α.val.1.val) * ‖d i‖ ^ (2 * α.val.2.val)
    (∑' i, ENNReal.ofReal (m i * ∫ t in 0..T, ‖periodicHigherFourierCoefficient hx hy s i (u t)‖ ^ 2)) =
      ENNReal.ofReal (∫ t in 0..T, ‖(u t).val α‖ ^ 2) := by
  intro c d m
  let μ := volume.restrict (Ioc 0 T)
  let C := Complex.ofRealCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
  let b := rectangleFourierBasis hx hy
  let P := (ContinuousLinearMap.proj α).comp (periodicSobolevHn Lx Ly s).subtypeL
  let v (t : ℝ) := C ((u t).val α)
  have im : MemLp v 2 μ := (C.comp P).comp_memLp' (Lp.memLp u)
  have eq (i : Fin 2 → ℤ) (t : ℝ) :
      ‖⟪b i,v t⟫_ℂ‖ ^ 2 = m i * ‖periodicHigherFourierCoefficient hx hy s i (u t)‖ ^ 2 := by
    have H := periodicSobolevHn_fourier_tests hx hy s (u t) α i
    change ⟪b i,v t⟫_ℂ = c i ^ α.val.1.val * (d i ^ α.val.2.val *
      periodicHigherFourierCoefficient hx hy s i (u t)) at H
    rw [H]
    simp only [norm_mul, norm_pow, mul_pow, m, pow_mul]
    rw [← pow_mul, ← pow_mul, mul_comm α.val.1.val 2, mul_comm α.val.2.val 2, mul_assoc,
      ← pow_mul (‖c i‖) 2 α.val.1.val, ← pow_mul (‖d i‖) 2 α.val.2.val]
  calc
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖⟪b i,v t⟫_ℂ‖ ^ 2 ∂μ) := by
      apply tsum_congr
      intro i
      congr 1
      rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ (fun t => (eq i t).symm))
    _ = ENNReal.ofReal (∫ t, ‖v t‖ ^ 2 ∂μ) := Analysis.tsum_ofReal_integral_modal_norm_sq b v im
    _ = _ := by
      rw [intervalIntegral.integral_of_le hT]
      congr 1
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t => congrArg (· ^ (2 : ℕ)) (norm_complexify ((u t).val α)))

set_option maxHeartbeats 2600000 in
/-- The order-`s` spectrum of a Bochner source is finite, with an explicit
comparison constant for the graph's maximum derivative norm. -/
theorem periodicUnitHigherIntegratedSpectralSource_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (F : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))) :
    (∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ s *
      ∫ t in 0..T, ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (F t)‖ ^ 2)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s + 1) * ‖F‖ ^ 2) := by
  let μ := volume.restrict (Ioc 0 T)
  let c (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier 1 (i 0)
  let d (i : Fin 2 → ℤ) := rectangleDerivativeMultiplier 1 (i 1)
  let I (i : Fin 2 → ℤ) := ∫ t in 0..T, ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (F t)‖ ^ 2
  let x (i : Fin 2 → ℤ) := (‖c i‖ ^ 2) ^ s
  let y (i : Fin 2 → ℤ) := (‖d i‖ ^ 2) ^ s
  let a₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
  let a₁ : PeriodicDerivativeIndex s := ⟨(⟨s, Nat.lt_succ_self s⟩,0), by simp⟩
  let a₂ : PeriodicDerivativeIndex s := ⟨(0,⟨s, Nat.lt_succ_self s⟩), by simp⟩
  have nn (i : Fin 2 → ℤ) : 0 ≤ I i := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hF (a : PeriodicDerivativeIndex s) : (∫ t in 0..T, ‖(F t).val a‖ ^ 2) ≤ ‖F‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← Analysis.integral_sq_norm_lp F]
    let P := (ContinuousLinearMap.proj a).comp (periodicSobolevHn 1 1 s).subtypeL
    apply MeasureTheory.integral_mono_ae
      ((P.comp_memLp' (Lp.memLp F)).integrable_norm_pow (by norm_num))
      ((Lp.memLp F).integrable_norm_pow (by norm_num))
    exact ae_of_all _ fun t => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (F t).val a) 2
  have hn := periodicHigherIntegratedDerivative_parseval zero_lt_one zero_lt_one hT s a₀ F
  have hx := periodicHigherIntegratedDerivative_parseval zero_lt_one zero_lt_one hT s a₁ F
  have hy := periodicHigherIntegratedDerivative_parseval zero_lt_one zero_lt_one hT s a₂ F
  have E₀ : (∑' i, ENNReal.ofReal (I i)) ≤ ENNReal.ofReal (‖F‖ ^ 2) := by
    simp only [a₀, Fin.val_zero, mul_zero, pow_zero, one_mul] at hn
    exact hn.le.trans (ENNReal.ofReal_le_ofReal (hF a₀))
  have E₁ : (∑' i, ENNReal.ofReal (x i * I i)) ≤ ENNReal.ofReal (‖F‖ ^ 2) := by
    simp only [a₁, Fin.val_zero, mul_zero, pow_zero, mul_one, pow_mul] at hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (hF a₁))
  have E₂ : (∑' i, ENNReal.ofReal (y i * I i)) ≤ ENNReal.ofReal (‖F‖ ^ 2) := by
    simp only [a₂, Fin.val_zero, mul_zero, pow_zero, one_mul, pow_mul] at hy
    exact hy.le.trans (ENNReal.ofReal_le_ofReal (hF a₂))
  let A := (3 : ℝ) ^ s
  have nA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑' i, ENNReal.ofReal (A * ((1 + x i + y i) * I i)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_pow_le (sq_nonneg ‖c i‖) (sq_nonneg ‖d i‖) s) (nn i)
    _ = ENNReal.ofReal A * ((∑' i, ENNReal.ofReal (I i)) + (∑' i, ENNReal.ofReal (x i * I i)) +
        (∑' i, ENNReal.ofReal (y i * I i))) := by
      simp only [ENNReal.ofReal_mul nA, ENNReal.tsum_mul_left, add_mul, one_mul]
      have nX (i) : 0 ≤ x i * I i := mul_nonneg (pow_nonneg (sq_nonneg _) _) (nn i)
      have nY (i) : 0 ≤ y i * I i := mul_nonneg (pow_nonneg (sq_nonneg _) _) (nn i)
      simp only [fun i => ENNReal.ofReal_add (add_nonneg (nn i) (nX i)) (nY i),
        fun i => ENNReal.ofReal_add (nn i) (nX i), ENNReal.tsum_add]
    _ ≤ ENNReal.ofReal A * ((ENNReal.ofReal (‖F‖ ^ 2) + ENNReal.ofReal (‖F‖ ^ 2)) + ENNReal.ofReal (‖F‖ ^ 2)) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add (sq_nonneg ‖F‖) (sq_nonneg ‖F‖),
        ← ENNReal.ofReal_add (add_nonneg (sq_nonneg ‖F‖) (sq_nonneg ‖F‖)) (sq_nonneg ‖F‖),
        ← ENNReal.ofReal_mul nA]
      congr 1
      dsimp [A]
      rw [pow_succ]
      ring

/-- The order-`s` squared Fourier Sobolev norm on the unit torus. -/
def periodicUnitFourierSquare (s : ℕ) (u : periodicSobolevHn 1 1 s) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ s *
    ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i u‖ ^ 2)

/-- The time integral of the order-`s` squared Fourier Sobolev norm. -/
def periodicUnitIntegratedFourierSquare (T : ℝ) (s : ℕ) (u : ℝ → periodicSobolevHn 1 1 s) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (periodicUnitFourierWeight i ^ s *
    ∫ t in 0..T, ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (u t)‖ ^ 2)

private theorem sqrt_toReal_le_of_mul {x y : ℝ≥0∞} (hy : y ≠ ⊤) {a : ℝ} (ha : 0 ≤ a)
    (h : x ≤ ENNReal.ofReal a * y) :
    Real.sqrt x.toReal ≤ Real.sqrt a * Real.sqrt y.toReal := by
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) h)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, Real.sqrt_mul ha]

set_option maxHeartbeats 2750000 in
/-- The explicit homogeneous bound in the manuscript's sum of Fourier
Sobolev norms, using the exact factor `sqrt (1 + (2π)⁻²)` on the time derivative. -/
theorem periodicHigherHomogeneousDiffusion_spectral_sum_norm_bound {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (g : periodicHigherEnergyGraph 1 1 T s) {KZ : ℝ} (hKZ : 0 ≤ KZ) :
    let F := periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2) g
    let ω := 2 * Real.pi
    let C := max T (2 + 2 / ω ^ 2)
    let V := Real.sqrt (periodicUnitIntegratedFourierSquare T (s + 2) g.val.1).toReal
    let Z := sSup (Set.range fun t : ↥(Icc 0 T) =>
      Real.sqrt (periodicUnitFourierSquare (s + 1) (periodicHigherContinuousTrace hT s g t)).toReal)
    let D := Real.sqrt (periodicUnitIntegratedFourierSquare T s g.val.2).toReal
    let Y := Real.sqrt (periodicUnitIntegratedFourierSquare T s F).toReal
    KZ * (V + Z) + D ≤ (KZ * (C + Real.sqrt C) + Real.sqrt (1 + ω⁻¹ ^ 2)) * Y := by
  intro F ω C V Z D Y
  let ρ (i : Fin 2 → ℤ) := ENNReal.ofReal (periodicUnitFourierWeight i ^ s)
  let S := periodicUnitIntegratedFourierSquare T s F
  have hw (i : Fin 2 → ℤ) : 0 ≤ periodicUnitFourierWeight i := by
    dsimp [periodicUnitFourierWeight]
    positivity
  have hS : S ≠ ⊤ := ne_of_lt ((periodicUnitHigherIntegratedSpectralSource_le hT s F).trans_lt ENNReal.ofReal_lt_top)
  have weight₀ (i : Fin 2 → ℤ) (a : ℝ) :
      ρ i * ENNReal.ofReal a = ENNReal.ofReal (periodicUnitFourierWeight i ^ s * a) :=
    (ENNReal.ofReal_mul (pow_nonneg (hw i) s)).symm
  have weight₁ (i : Fin 2 → ℤ) (a : ℝ) :
      ρ i * ENNReal.ofReal (periodicUnitFourierWeight i * a) = ENNReal.ofReal (periodicUnitFourierWeight i ^ (s + 1) * a) := by
    rw [weight₀, pow_succ, mul_assoc]
  have weight₂ (i : Fin 2 → ℤ) (a : ℝ) :
      ρ i * ENNReal.ofReal (periodicUnitFourierWeight i ^ 2 * a) = ENNReal.ofReal (periodicUnitFourierWeight i ^ (s + 2) * a) := by
    rw [weight₀, pow_add, mul_assoc]
  have H := periodicHigherHomogeneousDiffusion_spectral_bound hT s g ρ
  dsimp only at H
  have HV : periodicUnitIntegratedFourierSquare T (s + 2) g.val.1 ≤ ENNReal.ofReal (C ^ 2) * S := by
    have H₁ := H.1
    simp only [weight₂] at H₁
    simpa only [periodicUnitIntegratedFourierSquare, S, weight₀] using H₁
  have HD : periodicUnitIntegratedFourierSquare T s g.val.2 ≤ ENNReal.ofReal (1 + ω⁻¹ ^ 2) * S := by
    simpa only [periodicUnitIntegratedFourierSquare, S, weight₀] using H.2.2
  have HZ (t : ↥(Icc 0 T)) :
      periodicUnitFourierSquare (s + 1) (periodicHigherContinuousTrace hT s g t) ≤ ENNReal.ofReal C * S := by
    have H₂ := H.2.1 t
    simp only [weight₁] at H₂
    simpa only [periodicUnitFourierSquare, periodicUnitIntegratedFourierSquare, S, weight₀] using H₂
  have hC : 0 ≤ C := hT.trans (le_max_left _ _)
  have hV : V ≤ C * Y := by
    have M := sqrt_toReal_le_of_mul hS (sq_nonneg C) HV
    simpa only [Real.sqrt_sq hC] using M
  have hD : D ≤ Real.sqrt (1 + ω⁻¹ ^ 2) * Y := by
    exact sqrt_toReal_le_of_mul hS (by positivity) HD
  have hZ : Z ≤ Real.sqrt C * Y := by
    let _ : Nonempty ↥(Icc 0 T) := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
    apply csSup_le (Set.range_nonempty (f := fun t : ↥(Icc 0 T) =>
      Real.sqrt (periodicUnitFourierSquare (s + 1) (periodicHigherContinuousTrace hT s g t)).toReal))
    rintro z ⟨t,rfl⟩
    exact sqrt_toReal_le_of_mul hS hC (HZ t)
  calc
    _ ≤ KZ * (C * Y + Real.sqrt C * Y) + Real.sqrt (1 + ω⁻¹ ^ 2) * Y :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hV hZ) hKZ) hD
    _ = _ := by ring

end
end DufetelleMath.MathematicalFinance
