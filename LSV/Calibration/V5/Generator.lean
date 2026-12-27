/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Fibre
import Foundations.Analysis.PlanarWeakTests

/-!
# The conditional generator of the finite moment equation

All tests are ambient smooth functions with compact support. No support
restriction inside the factor interval is used.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Growth
variable {f g : Point → ℝ}

theorem times (hf : Growth P f) (hg : Measurable g)
    {C : ℝ} (hb : ∀ w ∈ d.domain, ‖g w‖ ≤ C) :
    Growth P (fun w => f w * g w) := by
  obtain ⟨K,hK,h⟩ := hf.bound
  refine ⟨hf.measurable.mul hg,K*(|C|+1),by positivity,fun w hw => ?_⟩
  rw [norm_mul,mul_right_comm K]
  exact mul_le_mul (h w hw) ((hb w hw).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) ((norm_nonneg _).trans (h w hw))

theorem test (hf : Growth P f) (φ : ℝ × ℝ →ᵇ ℝ) :
    Growth P (fun w => f w * φ w.2) :=
  hf.times (φ.continuous.measurable.comp measurable_snd) (fun _ _ => φ.norm_coe_le_norm _)

theorem mixed (B : Bounds P D) :
    Growth P (fun w => d.eta w * √(d.normalized w) * d.rho w) := by
  obtain ⟨K,hK,h⟩ := B.factor_growth.2.bound
  obtain ⟨C,hC,k⟩ := B.variance_growth.1.bound
  have he : Growth P (fun w => d.eta w * √(d.normalized w)) := by
    refine ⟨d.meta'.mul (continuous_sqrt.measurable.comp d.measurable_normalized),
      K+C,by positivity,fun w hw => ?_⟩
    have hv : 0 < d.normalized w := div_pos (d.V_pos _ hw.1 _ _ hw.2) (d.scale.positive _)
    have h₁ := h _ hw
    have h₂ := k _ hw
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h₁
    rw [Real.norm_of_nonneg hv.le] at h₂
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _),add_mul]
    have hs := sq_nonneg (|d.eta w|-√(d.normalized w))
    rw [sub_sq,sq_abs,sq_sqrt hv.le] at hs
    linarith only [hs,h₁,h₂,sq_nonneg (d.eta w),hv]
  exact he.times d.mrho (C := 1) (fun w hw => (d.correlation _ hw.1 _ _ hw.2).le)
end Growth

/-- Bounded representative of a smooth compact test or one of its derivatives. -/
def boundedTest (φ : smoothCompactTests) : ℝ × ℝ →ᵇ ℝ := by
  let b := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  exact BoundedContinuousFunction.mkOfBound ⟨φ,φ.property.1.continuous⟩
    (b.choose+b.choose) fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (b.choose_spec x) (b.choose_spec y))

def derivative (φ : smoothCompactTests) (v : ℝ × ℝ) : smoothCompactTests :=
  ⟨smoothTestDerivative v φ,(φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    φ.property.2.fderiv_apply ℝ v⟩

def dx (φ : smoothCompactTests) := derivative φ (1,0)
def dy (φ : smoothCompactTests) := derivative φ (0,1)

def priceTest (φ : smoothCompactTests) : ℝ × ℝ →ᵇ ℝ :=
  (2:ℝ)⁻¹ • (boundedTest (dx (dx φ)) - boundedTest (dx φ))

def factorTest (φ : smoothCompactTests) : ℝ × ℝ →ᵇ ℝ :=
  (2:ℝ)⁻¹ • boundedTest (dy (dy φ))

def Data.localRate (d : Data) (z : Inputs d ι) := d.a (z.1,z.2.2)

theorem Target.regular (H : Target d) :
    Regular (d.localRate (ι := ι)) := by
  refine ⟨d.ma.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)),fun t x => continuous_const (y := d.a (t,x)),
    fun _ => ⟨|H.amax|+1,by positivity,fun z _ => ?_⟩⟩
  have h := H.bounds _ (Ioc_subset_Icc_self z.1.property) z.2.2
  rw [Data.localRate,Real.norm_of_nonneg (H.amin_pos.le.trans h.1)]
  exact h.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

namespace Stage
variable (A : Stage P ι)

def multiplier (z : Inputs d ι) := d.localRate z * (A.mean d.normalized z)⁻¹

/-- The factor, price and cross contributions on a conditional fibre.
The common price multiplier is a divided by the conditional mean of V̄. -/
def generator (φ : smoothCompactTests) (z : Inputs d ι) :=
  A.mean (fun w => d.b w * boundedTest (dy φ) w.2) z +
  A.mean (fun w => d.eta w^2 * factorTest φ w.2) z +
  A.multiplier z * A.mean (fun w => d.normalized w * priceTest φ w.2) z +
  √(A.multiplier z) * A.mean (fun w =>
    d.eta w * √(d.normalized w) * d.rho w * boundedTest (dy (dx φ)) w.2) z

variable (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d)

include hL B H in
theorem generator_regular (φ : smoothCompactTests) : Regular (A.generator φ) := by
  have hr : Regular A.multiplier := H.regular.mul (A.inverse_regular hL B)
  have hb := A.regular_mean hL (B.factor_growth.1.test (boundedTest (dy φ)))
  have he := A.regular_mean hL (B.factor_growth.2.test (factorTest φ))
  have hv := A.regular_mean hL (B.variance_growth.1.test (priceTest φ))
  have hm := A.regular_mean hL ((Growth.mixed B).test (boundedTest (dy (dx φ))))
  exact ((hb.add he).add (hr.mul hv)).add (hr.sqrt.mul hm)

def action (φ : smoothCompactTests) (z : Inputs d ι) (y : ℝ) :=
  let w : Point := (z.1,z.2.2,y)
  let a := d.a (w.1,w.2.1) * d.normalized w / A.mean d.normalized z
  a/2 * (dx (dx φ) w.2 - dx φ w.2) + d.b w * dy φ w.2 +
    d.eta w^2/2 * dy (dy φ) w.2 + d.rho w * d.eta w * √a * dy (dx φ) w.2

include hL B H in
theorem generator_eq (φ : smoothCompactTests) (z : Inputs d ι) :
    Integrable (A.action φ z) (A.law z) ∧
    A.generator φ z = ∫ y, A.action φ z y ∂A.law z := by
  have hb := A.law_integrable hL (B.factor_growth.1.test (boundedTest (dy φ))) z
  have he := A.law_integrable hL (B.factor_growth.2.test (factorTest φ)) z
  have hv := (A.law_integrable hL (B.variance_growth.1.test (priceTest φ)) z).const_mul
    (A.multiplier z)
  have hm := (A.law_integrable hL ((Growth.mixed B).test (boundedTest (dy (dx φ)))) z).const_mul
    (√(A.multiplier z))
  have hi := ((hb.add he).add hv).add hm
  have ha : 0 < A.multiplier z := mul_pos
    (H.amin_pos.trans_le (H.bounds _ (Ioc_subset_Icc_self z.1.property) _).1)
    (inv_pos.mpr (A.denominator_pos hL B z))
  unfold generator
  simp only [mean_law,← integral_const_mul]
  rw [← integral_add' hb he,← integral_add' (hb.add he) hv,← integral_add' ((hb.add he).add hv) hm]
  have aux {g : ℝ → ℝ} (hi : Integrable g (A.law z)) (hh : g = A.action φ z) :
      Integrable (A.action φ z) (A.law z) ∧ (∫ y, g y ∂A.law z) = ∫ y, A.action φ z y ∂A.law z := by
    exact ⟨hi.congr (Filter.EventuallyEq.of_eq hh),congrArg (fun f => ∫ y, f y ∂A.law z) hh⟩
  apply aux hi
  funext y
  let w : Point := (z.1,z.2.2,y)
  have ha' : d.a (w.1,w.2.1) * d.normalized w / A.mean d.normalized z =
      A.multiplier z * d.normalized w := by
    unfold multiplier Data.localRate
    dsimp only [w]
    ring
  change d.b w * dy φ w.2 + d.eta w^2 * ((2:ℝ)⁻¹ * dy (dy φ) w.2) +
    A.multiplier z * (d.normalized w * ((2:ℝ)⁻¹ * (dx (dx φ) w.2 - dx φ w.2))) +
    √(A.multiplier z) * (d.eta w * √(d.normalized w) * d.rho w * dy (dx φ) w.2) = _
  unfold action
  dsimp only
  rw [ha',sqrt_mul ha.le]
  dsimp only [w]
  ring

end Stage
end
end LSV.Calibration.V5
