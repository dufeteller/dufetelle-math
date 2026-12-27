/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import Foundations.Analysis.LpBoundedMultiplier
import Foundations.Analysis.TimeEnergyAveraging
import Foundations.MeasureTheory.DensityRootConvergence

/-! Energy estimate for the scalar price equation on the lifted marginal. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev E := PeriodicRectangleL2 1 1
private abbrev H := periodicSobolevH1 1 1
private abbrev Coefficient := BoundedContinuousFunction (ℝ × ℝ) ℝ
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)

/-- The horizontal current of the scalar price equation, acting on the
lifted marginal and its horizontal derivative in L². -/
def periodicScalarPriceCurrent (principal drift : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    H →L[ℝ] E :=
  let value := (ContinuousLinearMap.fst ℝ E (E × E)).comp (periodicSobolevH1 1 1).subtypeL
  let gradient := (ContinuousLinearMap.fst ℝ E E).comp
    ((ContinuousLinearMap.snd ℝ E (E × E)).comp (periodicSobolevH1 1 1).subtypeL)
  (Analysis.lpBoundedMultiplier principal).comp gradient +
    (Analysis.lpBoundedMultiplier drift).comp value

/-- The scalar current controls the price derivative in the weak energy
test. The zeroth-order term costs at most the squared drift bound divided
by twice the ellipticity constant. -/
theorem periodicScalarPriceCurrent_energy (principal drift : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    {m K : ℝ} (hm : 0 < m) (hp : ∀ᵐ z ∂ν, m ≤ principal z)
    (hK : ∀ᵐ z ∂ν, |drift z| ≤ K) (u : H) :
    m / 2 * ‖u.val.2.1‖ ^ 2 - K ^ 2 / (2 * m) * ‖u.val.1‖ ^ 2 ≤
      ⟪periodicScalarPriceCurrent principal drift u, u.val.2.1⟫_ℝ := by
  let g : E := u.val.2.1
  let f : E := u.val.1
  let X := Analysis.lpBoundedMultiplier principal g
  let Y := Analysis.lpBoundedMultiplier drift f
  change m / 2 * ‖g‖ ^ 2 - K ^ 2 / (2 * m) * ‖f‖ ^ 2 ≤ ⟪X + Y, g⟫_ℝ
  have ig := (Lp.memLp g).integrable_sq
  have iff := (Lp.memLp f).integrable_sq
  have iLeft := (ig.const_mul (m / 2)).sub (iff.const_mul (K ^ 2 / (2 * m)))
  have h := integral_mono_ae iLeft (L2.integrable_inner (X + Y) g) (by
    filter_upwards [hp, hK, Lp.coeFn_add X Y, Analysis.lpBoundedMultiplier_coe principal g,
      Analysis.lpBoundedMultiplier_coe drift f] with z hP hB hXY hX hY
    simp only [Pi.sub_apply, Real.inner_apply]
    change m / 2 * (g z) ^ 2 - K ^ 2 / (2 * m) * (f z) ^ 2 ≤ _
    simp only [Pi.add_apply] at hXY
    rw [hXY, show X z = _ from hX, show Y z = _ from hY]
    have hPrincipal := mul_le_mul_of_nonneg_right hP (sq_nonneg (g z))
    have hDrift : -(K * |f z| * |g z|) ≤ drift z * f z * g z := by
      have hAbs := (neg_abs_le (drift z * f z * g z))
      rw [abs_mul, abs_mul] at hAbs
      have hBound := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (abs_nonneg (f z))) (abs_nonneg (g z))
      linarith
    have hYoung : K * |f z| * |g z| ≤ m / 2 * (g z) ^ 2 + K ^ 2 / (2 * m) * (f z) ^ 2 := by
      have h := sq_nonneg (m * |g z| - K * |f z|)
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h
      apply le_of_mul_le_mul_left ?_ (show 0 < 2 * m by positivity)
      field_simp [hm.ne']
      nlinarith
    linarith only [hPrincipal, hDrift, hYoung])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (ig.const_mul _) (iff.const_mul _), integral_const_mul, integral_const_mul,
    ← LSV.real_L2_norm_sq (Lp.memLp g), ← LSV.real_L2_norm_sq (Lp.memLp f), ← L2.inner_def] at h
  simpa only [Lp.toLp_coeFn] using h

set_option maxHeartbeats 1500000 in
/-- The scalar weak equation with projected source controls the lifted
marginal in Bochner H¹. The zero-trace condition is imposed by the same
time graph as for the original equation. -/
theorem norm_periodicScalarPriceMarginal_value_le {T m K : ℝ} (hm : 0 < m)
    (principal drift : ℝ → Coefficient)
    (hp : ∀ t ∈ Ioc 0 T, ∀ᵐ z ∂ν, m ≤ principal t z)
    (hK : ∀ t ∈ Ioc 0 T, ∀ᵐ z ∂ν, |drift t z| ≤ K)
    (U : periodicEnergyGraph 1 1 T)
    (F : Lp (periodicSobolevHminusOne 1 1) 2 (volume.restrict (Ioc 0 T)))
    (hfixed : ∀ᵐ t ∂volume.restrict (Ioc 0 T), periodicSobolevFibreProjection (U.val.1 t) = U.val.1 t)
    (hweak : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      F t (U.val.1 t) = ⟪periodicScalarPriceCurrent (principal t) (drift t) (U.val.1 t),
        (U.val.1 t).val.2.1⟫_ℝ + U.val.2 t (U.val.1 t)) :
    ‖U.val.1‖ ≤ (Real.exp ((m + K ^ 2 / m) * T) / (m / 2)) * ‖F‖ := by
  let k := m + K ^ 2 / m
  have source : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      m / 2 * ‖U.val.1 t‖ ^ 2 ≤ F t (U.val.1 t) - U.val.2 t (U.val.1 t) +
        k / 2 * periodicSobolevMass 1 1 (U.val.1 t) (U.val.1 t) := by
    filter_upwards [hfixed, hweak, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hFix hWeak ht
    let x := U.val.1 t
    have hZero : x.val.2.2 = 0 := by
      have h := congrArg (fun y : H => y.val.2.2) hFix
      rw [periodicSobolevFibreProjection_val] at h
      exact h.symm
    have normSq : ‖x‖ ^ 2 ≤ ‖x.val.1‖ ^ 2 + ‖x.val.2.1‖ ^ 2 := by
      change (max ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖)) ^ 2 ≤ _
      rw [hZero, norm_zero, max_eq_left (norm_nonneg _)]
      rcases le_total ‖x.val.1‖ ‖x.val.2.1‖ with h | h
      · rw [max_eq_right h]
        linarith only [sq_nonneg ‖x.val.1‖]
      · rw [max_eq_left h]
        linarith only [sq_nonneg ‖x.val.2.1‖]
    let D : H →L[ℝ] ℝ := U.val.2 t
    let B : H →L[ℝ] ℝ := F t
    let Jx := ⟪periodicScalarPriceCurrent (principal t) (drift t) x, x.val.2.1⟫_ℝ
    have equation : B x = Jx + D x := hWeak
    have mass : periodicSobolevMass 1 1 x x = ‖x.val.1‖ ^ 2 :=
      (periodicSobolevMass_apply x x).trans (real_inner_self_eq_norm_sq _)
    have coer : m / 2 * ‖x.val.2.1‖ ^ 2 - K ^ 2 / (2 * m) * ‖x.val.1‖ ^ 2 ≤ Jx :=
      periodicScalarPriceCurrent_energy (principal t) (drift t) hm (hp t ht) (hK t ht) x
    have rate : k / 2 = m / 2 + K ^ 2 / (2 * m) := by
      dsimp only [k]
      field_simp [hm.ne']
    change m / 2 * ‖x‖ ^ 2 ≤ B x - D x + k / 2 * periodicSobolevMass 1 1 x x
    calc
      _ ≤ m / 2 * (‖x.val.1‖ ^ 2 + ‖x.val.2.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left normSq (by positivity)
      _ = (m / 2 * ‖x.val.2.1‖ ^ 2 - K ^ 2 / (2 * m) * ‖x.val.1‖ ^ 2) +
          k / 2 * ‖x.val.1‖ ^ 2 := by rw [rate]; ring
      _ ≤ Jx + k / 2 * ‖x.val.1‖ ^ 2 := add_le_add coer le_rfl
      _ = _ := by rw [equation, add_sub_cancel_right, mass]
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  exact Analysis.norm_zeroTraceTimeGraph_value_le_of_coercive_pairing (periodicSobolevMass 1 1)
    (k := k) (c := m / 2) hk (by positivity)
    (fun x y => by simp only [periodicSobolevMass_apply]; exact real_inner_comm _ _)
    (fun x => by simp only [periodicSobolevMass_apply]; exact real_inner_self_nonneg)
    U F source

end
end DufetelleMath.MathematicalFinance
