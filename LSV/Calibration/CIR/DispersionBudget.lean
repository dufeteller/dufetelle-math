/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionFibre
import LSV.Calibration.CIR.InteriorMoment

/-!
# A uniform bound for the regular quotient under (10.16)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}

variable {c B H : ℝ}


theorem toll_square (ht : Budget U.law (U.toll 4) B) :
    Budget U.law (fun z => (1+U.J z^2)^2) (2*B) := by
  obtain ⟨hi,hh⟩ := (ht.scale (by norm_num : (0:ℝ) ≤ 2)).dominate
    (g := fun z => (1+U.J z^2)^2)
    ((measurable_const.add (U.J_meas.pow_const 2)).pow_const 2).aestronglyMeasurable
    (by
      filter_upwards with z
      rw [abs_of_nonneg (sq_nonneg _),toll,Even.pow_abs (by decide : Even (4:ℕ)),
        Even.pow_abs (by decide : Even (4:ℕ))]
      nlinarith only [sq_nonneg (1-U.J z^2),sq_nonneg (U.F.q.score z^2)])
  exact ⟨hi,(le_abs_self _).trans hh⟩

theorem dispersion_burden (D : Market) (P : Parameters) (hc : 0 < c) (hm : 2 ≤ (m:ℝ))
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∃ B > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ V : Construction (D.withTarget A) P μ m, V.Dispersion c →
        Budget V.law V.burden B := by
  obtain ⟨L,_,h⟩ := uniform_toll D P (m := m) (N := 4) (by norm_num) (by norm_num; exact_mod_cast hm)
  let K := max 1 (max (mass D.T m) (max (2*L) (secondCost P μ D.T m)))
  have hK : 0 < K := lt_max_of_lt_left one_pos
  refine ⟨2*(1+c)*K,by positivity,?_⟩
  intro a A ha V hd
  have ht := V.one_budget
  have hj := V.toll_square (h A ha V)
  have hy := V.conditional_second hi
  have h₁ : mass D.T m ≤ K := le_max_of_le_right (le_max_left ..)
  have h₂ : 2*L ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have h₃ : secondCost P μ D.T m ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  refine Dynamic.dispersion_budget (μ := V.law) (K := K) (J := fun z => 1+V.J z^2) (M := V.M)
    (ℒ := V.ℒ) hc.le ⟨ht.integrable,ht.upper.trans h₁⟩
    ⟨hj.integrable,hj.upper.trans h₂⟩ ⟨hy.integrable,hy.upper.trans h₃⟩
    ?_ V.burden_meas.aestronglyMeasurable
  filter_upwards [V.ae_fibres,V.dispersion_control hd] with z hz he
  exact ⟨by positivity,(Physical.mean_pos _ _).le,(V.ℒ_bounds hz).1,he.1⟩

theorem dispersion_power (hp : 1 < p) (hB : 0 < B) (h : Budget U.law U.burden B) :
    Budget U.law U.burden (B*U.N^(1/p)) := by
  have hp' := zero_lt_one.trans hp
  exact ⟨h.integrable,h.upper.trans (le_mul_of_one_le_right hB.le
    (one_le_rpow U.one_le (by positivity)))⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
