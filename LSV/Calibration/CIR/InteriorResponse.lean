/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorGeneration
import LSV.Calibration.CIR.InteriorRegularTime

/-!
# The time derivative of the transformed primitive under the Young limit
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

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)

open V5.Tests (value)
open Compensation (times)
open scoped ContDiff

open InteriorDensity (Dynamics Window avg)
variable {R : ℝ} (W : Window P R)


def dynamics : Dynamics D := ⟨L.M hi,L.M_meas hi⟩

theorem good_dates : ∀ᵐ t ∂times D.T, ∀ᵐ b ∂L.dateKernel t, (L.dynamics hi).good (t,b) := by
  have hh : ∀ᵐ p ∂L.occupation, (L.dynamics hi).good p :=
    L.occupation_mem.mono fun p hp => ⟨hp.1,hp.2,(L.M_pos hi _).le⟩
  apply Measure.ae_ae_of_ae_compProd hh

theorem avg_eq (n : ℕ) (z : Cell) :
    (fun t => avg L.dateKernel (W.U n) (t,z)) =
      (fun t => t*value (W.probe n z) (L.law t)) := by
  funext t
  dsimp only [avg,value]
  simp_rw [W.probe_value]
  rw [integral_const_mul]
  rfl

include hi in
theorem avg_reg (n : ℕ) (z : Cell) :
    AbsolutelyContinuousOnInterval (fun t => avg L.dateKernel (W.U n) (t,z)) 0 D.T := by
  rw [L.avg_eq W]
  exact (L.regular_dates hi (W.probe n z)).1

theorem avg_rate (n : ℕ) (z : Cell) :
    ∀ᵐ t ∂times D.T, avg L.dateKernel (W.rate (L.dynamics hi) n) (t,z) =
      2*deriv (fun s => avg L.dateKernel (W.U n) (s,z)) t := by
  let φ := W.probe n z
  have ht := L.action_dates hi φ
  rw [L.avg_eq W]
  filter_upwards [(L.regular_dates hi φ).2,L.good_dates hi,
    ((Measure.integrable_compProd_iff ht.1).mp ht).1] with t hd hg ha
  have hv : Integrable φ.val (L.dateKernel t) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  have he : avg L.dateKernel (W.rate (L.dynamics hi) n) (t,z) =
      ∫ b, 2*φ.val b + t*(2*L.action hi φ ((t,b.1),b.2)) ∂L.dateKernel t :=
    integral_congr_ae (hg.mono fun b hb => W.operator (L.dynamics hi) n (t,b) hb z)
  have he' : Integrable (fun b => L.action hi φ ((t,b.1),b.2)) (L.dateKernel t) := ha
  change _ = 2*deriv (fun s => s*value φ (L.law s)) t
  rw [he,hd,integral_add (hv.const_mul _) ((he'.const_mul _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  change 2*value φ (L.law t) + t*(2*L.response hi φ t) = _
  ring


end Young

end FirstMoment

end
end LSV.Calibration.CIR
