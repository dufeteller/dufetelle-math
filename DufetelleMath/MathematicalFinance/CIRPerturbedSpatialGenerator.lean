/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointGeneratorIntegrand
import DufetelleMath.MathematicalFinance.CIRVerticalCurrentGenerator
import DufetelleMath.MathematicalFinance.CIRJointCorrectionProfile
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorRates

/-! Reconstruction of the perturbed generator from the three physical increments. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "P" => (ℝ → ℝ)
local notation "U" => (Θ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

/-- Generator using the physical coefficients of the calibrated state. -/
noncomputable def cirPerturbedSpatialGenerator (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ)
    (w p : U → ℝ) (u : Param) (t : Θ) (φ : X) (z : Z) :=
  cirMarkedPriceVariance ν rate a w (V u.2.1) t z / 2 * (dx (dx φ) z - dx φ z) +
  cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) p
    (cirFactorDirectionE u.1) (V u.2.1) (V u.2.2) t z * dy (dx φ) z +
  cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB u.1) t z.2 * dy φ z +
  cirPerturbedFactorVariance ξ (cirFactorDirectionE u.1) t z.2 / 2 * dy (dy φ) z

private theorem scale_covariance {d e r K : ℝ}
    (h : ∀ ρ : ℝ, ρ*d + e = (ρ+r)*K - ρ) (c b : ℝ) :
    c + c*d + b*e = (c+b*r)*K := by
  linear_combination c * h 1 + (b-c) * h 0

/-- Two evaluations in the correlation variable suffice to restore its
original normalization, including at a zero of the reference profile. -/
theorem IsCIRJointCorrectionProfile.scaled {u : Param} {f g : D × D}
    (h : IsCIRJointCorrectionProfile u f g) (t : Θ) (z : Z) (c b : ℝ) :
    c + c*V f.2 t z + b*V g.2 t z =
      (c + b*V u.2.2 t z) * ((1+cirFactorDirectionE u.1 t z.2)*Real.sqrt (1+V u.2.1 t z)) := by
  apply scale_covariance
  exact fun ρ => (h.2.2 t z ρ).trans (by rw [mul_assoc])

private theorem generator_sum (m y a ξ c b w p d e v r k j q X₁ X₂ Y₁ Y₂ C : ℝ)
    (h : c + c*d + b*e = (c+b*r)*((1+k)*Real.sqrt (1+v))) :
    m*(a*(1+w)/2)*(X₂-X₁) + c*(1+p)*y*C + ξ^2/2*(q*Y₁+y*Y₂) +
    (m*(a/2)*v*(1+w)*(X₂-X₁) + c*y*d*(1+p)*C +
      (m*(a/2)*0*(1+w)*(X₂-X₁) + b*y*e*(1+p)*C) +
      ((1+y)*j*Y₁ + y*(ξ^2*((1+k)^2-1))/2*Y₂)) =
    a*m*(1+w)*(1+v)/2*(X₂-X₁) +
      (c+b*r)*y*(1+p)*(1+k)*Real.sqrt (1+v)*C +
      (ξ^2/2*q+(1+y)*j)*Y₁ + ξ^2*y*(1+k)^2/2*Y₂ := by
  linear_combination (y*(1+p)*C) * h

theorem IsCIRJointCorrectionProfile.generator {u : Param} {f g : D × D}
    (h : IsCIRJointCorrectionProfile u f g) (hT : 0 ≤ T)
    (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w p : U → ℝ) (t : Θ) (φ : X) (z : Z) :
    let W := fun x => 1+w (t,x)
    let R := fun x => 1+p (t,x)
    let b := ξ*Real.sqrt (a*rate/ν)
    cirPhysicalSpatialGenerator ν rate ξ (fun x => a*W x) (fun x => c t.val x*R x) φ z +
      (cirJointGeneratorIncrement ν rate a (c t.val) W R (V f.1 t) (V f.2 t) φ z +
       cirJointGeneratorIncrement ν rate a (fun _ => b) W R (V g.1 t) (V g.2 t) φ z +
       cirVerticalGeneratorIncrement hT ξ u.1 t.val φ z) =
      cirPerturbedSpatialGenerator ν rate a ξ c w p u t φ z := by
  intro W R b
  rw [h.1,h.2.1]
  unfold cirVerticalGeneratorIncrement
  rw [projIcc_val]
  exact generator_sum (rate*z.2/ν) z.2 a ξ (c t.val z.1) b (w (t,z.1)) (p (t,z.1))
    (V f.2 t z) (V g.2 t z) (V u.2.1 t z) (V u.2.2 t z)
    (cirFactorDirectionE u.1 t z.2) (cirFactorDirectionB u.1 t z.2)
    (ν-rate*z.2) (dx φ z) (dx (dx φ) z) (dy φ z) (dy (dy φ) z) (dy (dx φ) z)
    (h.scaled t z (c t.val z.1) b)

end DufetelleMath.MathematicalFinance
