/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FibreBudget
import LSV.Calibration.V5.FactorParts

/-!
# Polynomial form of the conditional entropy production

The only term left to integrate by parts in price is priceWork.
In particular no inverse instantaneous volatility occurs in the terms
to be integrated against the scalar density.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


private theorem work_algebra {ρ η a V M : ℝ} (hη : 0 < η) (ha : 0 < a)
    (hV : 0 < V) (hM : 0 < M) (J l b ay ky f g : ℝ) :
    let c := √(a*(V/M))
    (-(1/2:ℝ))*((c*f)^2 + 2*ρ*(c*f)*(η*g) + (η*g)^2) +
      (c*f)*(J/(2*c) - c*l/2 - ky/√V) + η*g*((b-ay/2)/η) =
    (J/2*f - a*(V/M)/2*(f^2+l*f)) +
      b*g - (1:ℝ)/2*((ay+g*η^2)*g) -
      √(a*M⁻¹)*((ky+g*(ρ*η*√V))*f) := by
  let c := √(a*(V/M))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c = √(a*M⁻¹) * √V := by
    rw [← sqrt_mul (by positivity),show a*M⁻¹*V = a*(V/M) by ring]
  have hi : c^2 = a*(V/M) := sq_sqrt (by positivity)
  have he : c*f*(J/(2*c)) = J/2*f := by field_simp
  have hk : c*f*(ky/√V) = √(a*M⁻¹)*ky*f := by rw [hc']; field_simp
  have hb : η*g*((b-ay/2)/η) = b*g - ay/2*g := by field_simp
  dsimp only
  rw [mul_sub,mul_sub,he,hk,hb]
  linarith only [congrArg (· * (f^2+l*f)) hi,congrArg (· * (ρ*f*η*g)) hc']

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d)

def priceWork (z : Inputs d ι) (D : Directions d) (ax S y : ℝ) :=
  let a := d.localRate z
  let H := A.centered φ z y
  (ax+a+a*S)/2*H - a*A.weight z y/2*(H^2 + D.l (z.1,z.2.2,y)*H)

def yWork (z : Inputs d ι) (D : Directions d) (y : ℝ) :=
  (D.aY (z.1,z.2.2,y) + A.vertical φ z y * d.eta (z.1,z.2.2,y)^2) * A.vertical φ z y

def xyWork (z : Inputs d ι) (D : Directions d) (y : ℝ) :=
  (D.kY (z.1,z.2.2,y) + A.vertical φ z y * cross d z.1 z.2.2 y) * A.centered φ z y

include hL B H in
theorem work_eq (z : Inputs d ι) (ax S : ℝ) (y : ℝ) (hy : y ∈ d.I) :
    A.work φ z D ax S y = A.priceWork φ z D ax S y +
      d.b (z.1,z.2.2,y)*A.vertical φ z y - (1:ℝ)/2*A.yWork φ z D y -
      √(A.multiplier z)*A.xyWork φ z D y := by
  have ht := Ioc_subset_Icc_self z.1.property
  have ha : 0 < d.localRate z := H.amin_pos.trans_le (H.bounds _ ht z.2.2).1
  have hv : 0 < d.normalized (z.1,z.2.2,y) :=
    div_pos (d.V_pos _ ht _ _ hy) (d.scale.positive _)
  exact work_algebra (d.eta_pos _ ht z.2.2 _ hy) ha hv (A.denominator_pos hL B z)
    (ax+d.localRate z+d.localRate z*S) (D.l (z.1,z.2.2,y)) (d.b (z.1,z.2.2,y))
    (D.aY (z.1,z.2.2,y)) (D.kY (z.1,z.2.2,y)) (A.centered φ z y) (A.vertical φ z y)

variable {B : Bounds P D} {z : Inputs d ι} (h : B.Good z.1 z.2.2)
include h
theorem work_grade (ax S : ℝ) :
    Grade P z.1 2 (A.priceWork φ z D ax S) ∧
    Grade P z.1 3 (A.yWork φ z D) ∧ Grade P z.1 2 (A.xyWork φ z D) := by
  have ht := Ioc_subset_Icc_self z.1.property
  obtain ⟨hb,hk,hl⟩ := h.derivatives ht
  have hg := (A.grade_vertical φ z).1
  have hc := A.grade_centered φ z
  have hw := A.grade_weight B z
  have he := Grade.growth B.factor_growth.2 ht z.2.2
  refine ⟨?_,?_,?_⟩
  · exact ((hc.const_mul _).mono ht (Nat.zero_le 2)).sub
      (((hw.const_mul _).div_const 2).mul ((hc.sq.mono ht (show 0 + 0 ≤ 1 by decide)).add
        (hl.mul hc)))
  · exact ((hb.mono ht (show 1 ≤ 1+1 by decide)).add (hg.mul he)).mul hg
  exact ((hk.mono ht (show 1 ≤ 1+1 by decide)).add (hg.mul (B.grade_cross ht _))).mul hc

include hL hφ H in
theorem work_identity (ax S : ℝ) :
    (∫ y, A.work φ z D ax S y ∂A.law z) =
    (∫ y, A.priceWork φ z D ax S y ∂A.law z) +
    (∫ y, d.b (z.1,z.2.2,y) * A.vertical φ z y ∂A.law z) +
    (1:ℝ)/2*(∫ y, d.eta (z.1,z.2.2,y)^2 * A.verticalSlope φ z y ∂A.law z) +
    √(A.multiplier z)*(∫ y, cross d z.1 z.2.2 y * rawMixed φ z y ∂A.law z) := by
  obtain ⟨hp,hy,hxy⟩ := A.work_grade φ h ax S
  have ht := Ioc_subset_Icc_self z.1.property
  have hb := (Grade.growth B.factor_growth.1 ht z.2.2).mul (A.grade_vertical φ z).1
  have ip := A.integrable_grade hL (z := z) hp (by decide)
  have ib := A.integrable_grade hL (z := z) hb (by decide)
  have iy := A.integrable_grade hL (z := z) hy (by decide)
  have ixy := A.integrable_grade hL (z := z) hxy (by decide)
  have ii : Integrable (fun y => A.priceWork φ z D ax S y + d.b (z.1,z.2.2,y) * A.vertical φ z y - (1:ℝ)/2*A.yWork φ z D y) (A.law z) := (ip.fun_add ib).sub (iy.const_mul _)
  rw [integral_congr_ae ((A.supported z).mono (A.work_eq φ hL B H z ax S)),
    integral_sub ii (ixy.const_mul _),
    integral_sub (ip.fun_add ib) (iy.const_mul _),integral_add ip ib,
    integral_const_mul,integral_const_mul,
    A.diagonal_parts φ hφ hL h,A.mixed_parts φ hφ hL h]
  unfold yWork xyWork
  ring

end Stage
end
end LSV.Calibration.V5
