/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transition

/-!
# Factor equation on the closed half-line without a Feller assumption
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation

structure Parameters where
  κ : ℝ
  θ : ℝ
  σ : ℝ
  hk : 0 < κ
  ht : 0 < θ
  hs : 0 < σ

namespace Parameters
variable (P : Parameters)

def ν := 2*P.κ*P.θ/P.σ^2
def c := cirC P.κ P.σ
def d (t : ℝ) := exp (-P.κ*t)
def drift (y : ℝ) := P.κ*(P.θ-y)
def generator (y v w : ℝ) := P.drift y * v + P.σ^2*y/2*w

theorem positive : 0 < P.ν :=
  div_pos (mul_pos (mul_pos (by norm_num) P.hk) P.ht) (sq_pos_of_pos P.hs)

theorem index : P.ν*P.σ^2/2 = P.κ*P.θ := by
  unfold ν
  have := P.hs
  field_simp

theorem c_pos {t : ℝ} (ht : 0 < t) : 0 < P.c t :=
  cirC_positive _ _ _ P.hk P.hs ht

theorem c_lower {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (P.σ^2 * P.d T / 2)*t ≤ P.c t := by
  have hk := P.hk
  have hkt := mul_nonneg hk.le ht
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (P.κ*t)) (Real.exp_pos (-(P.κ*t))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left htT hk.le))) hkt
  have hh : P.κ*t*exp (-(P.κ*T)) ≤ 1-exp (-(P.κ*t)) := by nlinarith only [h,he]
  unfold c cirC d
  rw [le_div_iff₀ (by positivity)]
  simp only [neg_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg P.σ)]

end Parameters

/-- Bounded time-dependent tests on [0,t] × [0,∞). The combination
∂ₛφ + Lφ is required to be bounded, allowing backward solutions. -/
structure Test (P : Parameters) (t : ℝ) where
  f : ℝ → ℝ → ℝ
  rate : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  dyy : ℝ → ℝ → ℝ
  continuous : ∀ F ∈ ({f,rate,dy,dyy} : Set (ℝ → ℝ → ℝ)),
    ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ Ici 0)
  time : ∀ s ∈ Icc 0 t, ∀ y ≥ 0, HasDerivAt (fun r => f r y) (rate s y) s
  first : ∀ s ∈ Icc 0 t, ∀ y ≥ 0, HasDerivAt (f s) (dy s y) y
  second : ∀ s ∈ Icc 0 t, ∀ y ≥ 0, HasDerivAt (dy s) (dyy s y) y
  bound : ∃ K : ℝ, ∀ s ∈ Icc 0 t, ∀ y ≥ 0,
    |f s y| + |rate s y + P.generator y (dy s y) (dyy s y)| ≤ K

/-- Weak time-dependent equation for a family of factor marginals.
No density, boundary trace, or strict positivity enters this condition. -/
structure FactorEquation (P : Parameters) (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) : Prop where
  nonnegative : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂(Q t : Measure ℝ), 0 ≤ y
  evolution : ∀ t ∈ Ioc 0 T, ∀ φ : Test P t,
    (∫ y, φ.f t y ∂(Q t : Measure ℝ)) = (∫ y, φ.f 0 y ∂(Q 0 : Measure ℝ)) +
      ∫ s in Ioc 0 t, ∫ y, φ.rate s y + P.generator y (φ.dy s y) (φ.dyy s y) ∂(Q s : Measure ℝ)


end
end LSV.Calibration.CIR
