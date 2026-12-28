/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorRates
import DufetelleMath.MathematicalFinance.CIRPerturbedCoefficientBall
import DufetelleMath.MathematicalFinance.CIRMarkedPhysicalSlice

/-! Identification and interior nondegeneracy of the calibrated diffusion rates. -/

open Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)

/-- The price diffusion uses the positive calibrated root and the full
price-dependent variance perturbation inside the square root. -/
noncomputable def cirMarkedPriceVolatility (ν rate a : ℝ) (y : U → ℝ)
    (ev : Θ → Z → ℝ) (t : Θ) (z : Z) :=
  Real.sqrt (a*rate/ν) * (1+y (t,z.1)) * Real.sqrt (z.2*(1+ev t z))

/-- The factor volatility multiplier acts outside the square root. -/
noncomputable def cirPerturbedFactorVolatility (ξ : ℝ) (es : Θ → ℝ → ℝ) (t : Θ) (v : ℝ) :=
  ξ * Real.sqrt v * (1+es t v)

variable {ν rate a ξ r δ ρ₀ : ℝ} {h m k l w y : Icc (0 : ℝ) T × ℝ → ℝ}
    {eb es : Icc (0 : ℝ) T → ℝ → ℝ} {ev eρ : Icc (0 : ℝ) T → ℝ × ℝ → ℝ} {c : ℝ → ℝ → ℝ}

/-- The two calibrated scalar multipliers use the same positive root. -/
theorem IsCIRMarkedCalibration.positive_root {Ω : Type} {h m k l w y : Ω → ℝ}
    (hcal : IsCIRMarkedCalibration h m k l w y) (x : Ω) :
    0 < 1 + y x ∧ (1 + y x)^2 = 1 + w x := by
  obtain ⟨_,hq,hw,hy⟩ := hcal x
  rw [hy,hw,Real.sq_sqrt hq.le]
  exact ⟨Real.sqrt_pos.mpr hq,rfl⟩

theorem cirMarkedPriceVariance_eq_sq (hcal : IsCIRMarkedCalibration h m k l w y)
    (t : Θ) (z : Z) (hA : 0 ≤ a*rate/ν) (hz : 0 ≤ z.2) (hv : 0 ≤ 1 + ev t z) :
    cirMarkedPriceVariance ν rate a w ev t z =
      (cirMarkedPriceVolatility ν rate a y ev t z)^2 := by
  unfold cirMarkedPriceVariance cirMarketPriceVariance cirMarkedPriceVolatility
  rw [mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt (mul_nonneg hz hv),
    (hcal.positive_root (t,z.1)).2]
  ring

theorem cirPerturbedFactorVariance_eq_sq (ξ : ℝ) (es : Θ → ℝ → ℝ) (t : Θ) (v : ℝ)
    (hv : 0 ≤ v) :
    cirPerturbedFactorVariance ξ es t v = (cirPerturbedFactorVolatility ξ es t v)^2 := by
  unfold cirPerturbedFactorVariance cirPerturbedFactorVolatility
  rw [mul_pow,mul_pow,Real.sq_sqrt hv]

theorem cirPerturbedFactorDrift_eq (ν ξ : ℝ) (hr : 0 < rate) (eb : Θ → ℝ → ℝ) (t : Θ) (v : ℝ) :
    cirPerturbedFactorDrift ν rate ξ eb t v =
      (ξ^2*rate/2)*(ν/rate-v) + (1+v)*eb t v := by
  unfold cirPerturbedFactorDrift
  rw [mul_sub]
  field_simp

private theorem perturbedCovariance_eq (d ξ ρ e v y s b : ℝ) (hv : 0 ≤ v) :
    (ξ*d*ρ + ξ*d*e) * v * (1+y) * (1+s) * Real.sqrt (1+b) =
      (ρ+e) * (d*(1+y)*Real.sqrt (v*(1+b))) * (ξ*Real.sqrt v*(1+s)) := by
  rw [Real.sqrt_mul hv]
  calc
    _ = (ξ*d*ρ + ξ*d*e) * (Real.sqrt v * Real.sqrt v) * (1+y) * (1+s) * Real.sqrt (1+b) := by
      rw [Real.mul_self_sqrt hv]
    _ = _ := by ring

/-- The covariance identity requires no division by the base correlation,
and also holds at a vanishing factor. -/
theorem cirPerturbedMarketCovariance_eq (t : Θ) (z : Z) (hz : 0 ≤ z.2)
    (hc : c t.val z.1 = ξ*Real.sqrt (a*rate/ν)*ρ₀)
    (y : U → ℝ) (es : Θ → ℝ → ℝ) (ev eρ : Θ → Z → ℝ) :
    cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) y es ev eρ t z =
      (ρ₀ + eρ t z) * cirMarkedPriceVolatility ν rate a y ev t z *
        cirPerturbedFactorVolatility ξ es t z.2 := by
  unfold cirPerturbedMarketCovariance
  rw [hc]
  exact perturbedCovariance_eq _ _ _ _ _ _ _ _ hz

private theorem perturbedDeterminant_pos {ρ σ η : ℝ}
    (hc : |ρ| < 1) (hs : 0 < σ) (he : 0 < η) :
    0 < σ^2 * η^2 - (ρ*σ*η)^2 := by
  have hp := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hc)
  rw [show σ^2 * η^2 - (ρ*σ*η)^2 = (1-ρ^2)*σ^2*η^2 by ring]
  exact mul_pos (mul_pos hp (pow_pos hs 2)) (pow_pos he 2)

/-- The four physical rates coincide with those of the calibrated generator,
including at the boundary. The covariance matrix has positive determinant
throughout the open factor half-plane. -/
theorem IsCIRMarkedCalibration.perturbedRates (hcal : IsCIRMarkedCalibration h m k l w y)
    (hν : 1 < ν) (hr : 0 < rate) (ha : 0 < a) (t : Θ) (z : Z) (hz : 0 ≤ z.2)
    (hc : c t.val z.1 = ξ*Real.sqrt (a*rate/ν)*ρ₀)
    (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hpt : IsCIRPerturbedCoefficientPoint (ξ^2*rate/2) (ν/rate) ξ r δ z.2
      (eb t z.2) (es t z.2) (ev t z) (eρ t z) ρ₀) :
    let σ := cirMarkedPriceVolatility ν rate a y ev t z
    let η := cirPerturbedFactorVolatility ξ es t z.2
    let V := cirMarkedPriceVariance ν rate a w ev t z
    let C := cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) y es ev eρ t z
    let D := cirPerturbedFactorVariance ξ es t z.2
    V = σ^2 ∧ C = (ρ₀ + eρ t z)*σ*η ∧ D = η^2 ∧
      cirPerturbedFactorDrift ν rate ξ eb t z.2 =
        (ξ^2*rate/2)*(ν/rate-z.2) + (1+z.2)*eb t z.2 ∧
      (0 < z.2 → 0 < σ ∧ 0 < η ∧ 0 < V*D-C^2) := by
  intro σ η V C D
  have hA := div_pos (mul_pos ha hr) (zero_lt_one.trans hν)
  have hv := hball.multiplier_pos.trans_le hpt.variance_multiplier.1
  have hs := hball.multiplier_pos.trans_le hpt.volatility_multiplier.1
  have hV : V = σ^2 := cirMarkedPriceVariance_eq_sq hcal t z hA.le hz hv.le
  have hC : C = (ρ₀ + eρ t z)*σ*η := cirPerturbedMarketCovariance_eq t z hz hc y es ev eρ
  have hD : D = η^2 := cirPerturbedFactorVariance_eq_sq ξ es t z.2 hz
  refine ⟨hV,hC,hD,cirPerturbedFactorDrift_eq ν ξ hr eb t z.2,?_⟩
  intro hp
  have hσ : 0 < σ := mul_pos
    (mul_pos (Real.sqrt_pos.mpr hA) (hcal.positive_root (t,z.1)).1)
    (Real.sqrt_pos.mpr (mul_pos hp hv))
  have hη : 0 < η := mul_pos (mul_pos hball.xi_pos (Real.sqrt_pos.mpr hp)) hs
  refine ⟨hσ,hη,?_⟩
  rw [hV,hD,hC]
  exact perturbedDeterminant_pos hpt.correlation_lt hσ hη

end DufetelleMath.MathematicalFinance
