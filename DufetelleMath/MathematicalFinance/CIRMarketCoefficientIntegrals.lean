/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedSignedState
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw

/-! Integrability of the physical drift and covariance evaluated on the relative solution. -/

open MeasureTheory Filter Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

section

variable {Ω : Type} {h m k w y : Ω → ℝ}

/-- Uniform bounds on both multipliers follow from the three relative
bounds. This does not require a vanishing zeroth moment. -/
theorem IsCIRRelativeCalibration.multiplier_bounds (he : IsCIRRelativeCalibration h m k w y)
    (z : Ω) : |1 + w z| ≤ 9/2 ∧ |1 + y z| ≤ 3 := by
  obtain ⟨hh,hm,hk,hq,hw,hy⟩ := he z
  let q := (1+h z)*(1+m z)/(1+k z)
  have hq' : q ≤ 9/2 := by
    have h₁ := abs_le.mp hh
    have h₂ := abs_le.mp hm
    have h₃ := abs_le.mp hk
    have hp : (1 + h z)*(1 + m z) ≤ (3/2 : ℝ)*(3/2) :=
      mul_le_mul (by linarith only [h₁.2]) (by linarith only [h₂.2])
        (by linarith only [h₂.1]) (by norm_num)
    exact (div_le_iff₀ (by linarith only [h₃.1] : 0 < 1 + k z)).mpr
      (by linarith only [hp,h₃.1])
  rw [hw,hy,abs_of_pos hq,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨hq',(Real.sqrt_le_iff.mpr ⟨by norm_num,hq'.trans (by norm_num)⟩)⟩

end

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (Θ × ℝ)

/-- The physical quadratic variation rate of log price. -/
noncomputable def cirMarketPriceVariance (ν rate a : ℝ) (w : (Icc (0 : ℝ) T × ℝ) → ℝ) (tx : U) (z : ℝ) : ℝ :=
  a * (rate*z/ν) * (1+w tx)

/-- The covariance uses the fixed reference coefficient and the positive
square root of the relative multiplier. -/
noncomputable def cirMarketCrossCovariance (c : ℝ → ℝ → ℝ) (y : (Icc (0 : ℝ) T × ℝ) → ℝ) (tx : U) (z : ℝ) : ℝ :=
  c tx.1.val tx.2 * z * (1+y tx)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w y : (Icc (0 : ℝ) T × ℝ) → ℝ)
  (tx : Ω → (Icc (0 : ℝ) T × ℝ)) (z : Ω → ℝ)

/-- The five scalar entries of the generator are integrable, both on
each slice and on the joint space-time law. -/
def HasIntegrableCIRMarketCoefficients (μ₀ : Measure Ω) : Prop :=
  let V := fun i => cirMarketPriceVariance ν rate a w (tx i) (z i)
  Integrable (fun i => -V i / 2) μ₀ ∧
  Integrable (fun i => ξ^2/2 * (ν-rate*z i)) μ₀ ∧
  Integrable V μ₀ ∧
  Integrable (fun i => cirMarketCrossCovariance c y (tx i) (z i)) μ₀ ∧
  Integrable (fun i => ξ^2 * z i) μ₀

theorem hasIntegrableCIRMarketCoefficients [IsFiniteMeasure μ]
    (ht : Measurable tx) (hz : Integrable z μ)
    (hc : Measurable (fun s : ℝ × ℝ => c s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c t x| ≤ C)
    {h m k : (Icc (0 : ℝ) T × ℝ) → ℝ} (he : IsCIRRelativeCalibration h m k w y)
    (hw : Measurable w) (hy : Measurable y) :
    HasIntegrableCIRMarketCoefficients ν rate a ξ c w y tx z μ := by
  have hv : Integrable (fun i => cirMarketPriceVariance ν rate a w (tx i) (z i)) μ := by
    refine (((hz.const_mul rate).div_const ν).const_mul a).mul_bdd (c := 9/2)
      (measurable_const.add (hw.comp ht)).aestronglyMeasurable ?_
    exact ae_of_all _ fun i => (he.multiplier_bounds (tx i)).1
  refine ⟨hv.neg.div_const 2,((integrable_const ν).sub (hz.const_mul rate)).const_mul _,
    hv,?_,hz.const_mul _⟩
  obtain ⟨hcm,C,_,hC⟩ := hc
  have hm := hcm.comp ((measurable_subtype_coe.comp ht.fst).prodMk ht.snd)
  have hi : Integrable (fun i => c (tx i).1.val (tx i).2 * z i) μ :=
    hz.bdd_mul (c := C) hm.aestronglyMeasurable
      (ae_of_all _ fun i => hC (tx i).1.val (tx i).2)
  exact hi.mul_bdd (c := 3) (measurable_const.add (hy.comp ht)).aestronglyMeasurable
    (ae_of_all _ fun i => (he.multiplier_bounds (tx i)).2)

end DufetelleMath.MathematicalFinance
