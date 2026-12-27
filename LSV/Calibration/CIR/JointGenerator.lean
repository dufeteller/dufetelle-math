/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointTests

/-!
# The generator conditional on a price and a law-mean pair
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Joint
variable {f g : ℝ × ℝ → ℝ} {a : Sample} {u : ℕ → Sample}


def reaction (P : Parameters) (φ : smoothCompactTests) (w : ℝ × ℝ) :=
  P.generator w.2 (dy φ w) (dy (dy φ) w)

def slope (φ : smoothCompactTests) (w : ℝ × ℝ) := dx (dx φ) w - dx φ w

theorem compact (φ : smoothCompactTests) : Compact φ :=
  ⟨φ.property.1.continuous,φ.property.2⟩

theorem compact_reaction (P : Parameters) (φ : smoothCompactTests) : Compact (reaction P φ) := by
  refine ⟨?_,(dy φ).property.2.mul_left.add (dy (dy φ)).property.2.mul_left⟩
  have hh := (dy φ).property.1.continuous
  have hh' := (dy (dy φ)).property.1.continuous
  unfold reaction Parameters.generator Parameters.drift
  fun_prop

theorem compact_slope (φ : smoothCompactTests) : Compact (slope φ) :=
  ⟨(compact (dx (dx φ))).1.sub (compact (dx φ)).1,
    (dx (dx φ)).property.2.sub (dx φ).property.2⟩

def generator (D : Market) (P : Parameters) (φ : smoothCompactTests) (z : Site) (a : Sample) :=
  R (fibre (reaction P φ) z) a + v D z * S (fibre (slope φ) z) a +
    Projection.b D P z * mixed (fibre (dy (dx φ)) z) a

theorem stable (D : Market) (P : Parameters) (φ : smoothCompactTests) : Stable D (generator D P φ) :=
  (((compact_reaction P φ).stable_R D).add (((compact_slope φ).stable_S D).mul
    (Projection.v_meas D) (fun _ hz => Projection.v_bound D hz))).add
      (((compact (dy (dx φ))).stable_mixed D).mul (Projection.b_meas D P)
        (fun _ hz => Projection.b_bound D P hz))

def raw (D : Market) (P : Parameters) (φ : smoothCompactTests) (z : Site) (m y : ℝ) :=
  fibre (reaction P φ) z y + (v D z/m)*fibre (weighted (slope φ)) z y +
    (Projection.b D P z/√m)*fibre (weighted (dy (dx φ))) z y

theorem average (D : Market) (P : Parameters) (φ : smoothCompactTests) (z : Site)
    (a : Sample) (ha : Admissible a.state) :
    (∫ y, raw D P φ z a.mean y ∂draw a) = generator D P φ z a := by
  have h₀ := (compact_reaction P φ).integrable z a
  have h₁ := ((compact_slope φ).weight.integrable z a).const_mul (v D z/a.mean)
  have h₂ := ((compact (dy (dx φ))).weight.integrable z a).const_mul (Projection.b D P z/√a.mean)
  have he : R (fibre (weighted (slope φ)) z) a = a.mean * S (fibre (slope φ) z) a :=
    Young.numerator _ a ha
  unfold raw
  rw [integral_add (h₀.fun_add h₁) h₂,integral_add h₀ h₁]
  simp_rw [integral_const_mul]
  rw [generator,Projection.mixed_eq _ _ ha]
  unfold R at he ⊢
  rw [he,div_mul_eq_mul_div,← mul_assoc, mul_right_comm (v D z) a.mean,
    mul_div_cancel_right₀ _ ha.bias.positive.ne']
  change _ + _ + _ * (∫ y, timesId (fibre (dy (dx φ)) z) y ∂draw a) = _
  ring

theorem raw_eq {p : Cylinder → ℝ} {z : Site} {y m : ℝ}
    (P : Parameters) (φ : smoothCompactTests) (ht : z.1 ∈ Icc 0 D.T) (hy : 0 < y)
    (he : m = Physical.mean p z) :
    Physical.action D P p φ (point (z,y)) = raw D P φ z m y := by
  have hd : 0 ≤ D.a z := (D.H.positive.trans_le (D.H.bounds _ ht _).1).le
  have hh := Physical.mean_pos p z
  simp only [Physical.action,Physical.covariance,Physical.price,Physical.variance,point,
    cylinderPoint,Market.data,raw,reaction,Parameters.generator,slope,fibre,weighted,
    v,Projection.b,he,Real.sqrt_div (mul_nonneg hd hy.le),Real.sqrt_mul hd,
    mul_pow,Real.sq_sqrt hy.le]
  have hh' := sqrt_pos_of_pos hh
  field_simp
  rw [Real.sq_sqrt hy.le]
  ring

end Joint


end FirstMoment

end
end LSV.Calibration.CIR
