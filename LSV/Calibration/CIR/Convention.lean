/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Model
import LSV.Calibration.V5.Drivers
import LSV.StrongExistence.CIRFactorUniqueness

/-!
# The two choices of independent Brownian drivers in Theorem 2
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (Cylinder Point pathHorizon)
open OriginalLSVCoefficientValues
variable {D : Market} {P : Parameters}


inductive Convention (D : Market) where
  | price (timeOnly : ∀ t ∈ Icc 0 D.T, ∀ x, D.ρ (t,x) = D.ρ (t,0))
  | factor

namespace Convention
variable (c : Convention D)

def r : ℝ → ℝ := match c with
  | .price _ => fun t => D.ρ (t,0)
  | .factor => fun _ => 1

def e : ℝ × ℝ → ℝ := match c with
  | .price _ => fun _ => 1
  | .factor => D.ρ

theorem mr : Measurable c.r := by
  cases c
  · exact D.measurable.comp (measurable_id.prodMk measurable_const)
  · exact measurable_const

theorem me : Measurable c.e := by
  cases c
  · exact measurable_const
  · exact D.measurable

theorem bound {t : ℝ} (ht : t ∈ Icc 0 D.T) : |c.r t| ≤ 1 := by
  cases c
  · exact (D.bound t ht 0).trans D.strict.le
  · exact le_of_eq (abs_one)

theorem e_bound {t : ℝ} (ht : t ∈ Icc 0 D.T) (x : ℝ) : |c.e (t,x)| ≤ 1 := by
  cases c
  · exact le_of_eq (abs_one)
  · exact (D.bound t ht x).trans D.strict.le

def row (P : Parameters) : TwoDriverScalarCoefficients :=
  fixedMomentFactor (fun z => P.drift z.2) (fun z => P.σ * √z.2)
    (fun z => c.r z.1) (by unfold Parameters.drift; fun_prop) (by fun_prop)
    (c.mr.comp measurable_fst)

theorem row_bound (P : Parameters) {t R : ℝ} (ht : t ∈ Icc 0 D.T)
    {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) :
    (c.row P).BoundedAt (P.κ * (P.θ+R) + P.σ * √R) t z := by
  have h := c.bound ht
  have hR : |z.2| ≤ R := (le_max_right _ _).trans hz
  have h₀ := (abs_nonneg _).trans hR
  have hk := P.hk
  have hs := P.hs
  have hθ := P.ht
  have aux {a : ℝ} (ha : |a| ≤ 1) :
      |P.σ * √z.2 * a| ≤ P.κ * (P.θ+R) + P.σ * √R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ P.σ * √z.2)]
    exact (mul_le_of_le_one_right (by positivity) ha).trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_trans (le_abs_self _) hR)) hs.le).trans
        (le_add_of_nonneg_left (by positivity)))
  refine ⟨?_,aux h,aux ?_⟩
  · change |P.κ*(P.θ-z.2)| ≤ _
    rw [abs_mul,abs_of_pos hk]
    refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (abs_of_pos hθ).le hR)) hk.le) (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

theorem row_gap (P : Parameters) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (x y : ℝ × ℝ) (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    (x.2-y.2)*((c.row P).drift (t,x)-(c.row P).drift (t,y)) ≤ 0 ∧
    ((c.row P).diffusion₁ (t,x)-(c.row P).diffusion₁ (t,y))^2 +
    ((c.row P).diffusion₂ (t,x)-(c.row P).diffusion₂ (t,y))^2 ≤
      |x.2-y.2| * P.σ^2 := by
  have h := c.bound ht
  have h₂ : 0 ≤ 1-(c.r t)^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2)
  dsimp only [row,fixedMomentFactor,Parameters.drift]
  constructor
  · have := P.hk
    rw [show (x.2-y.2)*(P.κ*(P.θ-x.2)-P.κ*(P.θ-y.2)) = - (P.κ*(x.2-y.2)^2) by ring]
    exact neg_nonpos.mpr (by positivity)
  simp only [← sub_mul,mul_pow,Real.sq_sqrt h₂]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (cir_square_root_gap hx hy)
    (sq_nonneg P.σ))
  ring

end Convention

end
end LSV.Calibration.CIR
