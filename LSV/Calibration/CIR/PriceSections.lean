/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Residual
import LSV.Calibration.CIR.SegmentCost

/-!
# Full price sections for comparison of the biased roots
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}


theorem price_slices {f : Cylinder → ℝ} (hi : Integrable f (S.area.prod ray)) :
    ∀ᵐ t ∂S.time, Integrable (fun z : ℝ × ℝ => f ((t,z.1),z.2)) (S.space.prod ray) :=
  ((measurePreserving_prodAssoc S.time S.space ray).symm.integrable_comp_of_integrable hi).prod_right_ae

def validLine (L : F.Limit) (S : Strip D) (G : Cylinder → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ y ∂ray, Line.Regular (fun u => L.root .price ((t,u),y)) (fun u => G ((t,u),y))
    (-S.K) S.K ∧ Integrable (fun u => G ((t,u),y)^2) S.space

theorem Energy.valid (h : L.Energy .price m G) (S : Strip D) :
    ∀ᵐ t ∂S.time, L.validLine S G t := by
  have ht : S.time ≤ (D.model P).clock :=
    Measure.restrict_mono (Icc_subset_Icc S.start.le le_rfl) le_rfl
  have hh := Measure.ae_ae_of_ae_prod (μ := (D.model P).clock) (ν := ray) h.lines
  filter_upwards [ae_mono ht hh,price_slices (h.price_square S)] with t h₁ h₂
  filter_upwards [h₁,h₂.prod_left_ae,ae_restrict_mem measurableSet_Ioi] with y hy hi hp
  refine ⟨hy _ (mem_univ _) _ (mem_univ _) (by linarith [S.large]),?_⟩
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (m.bounds hp).1.ne') _).mp hi

structure AtPrice (L : F.Limit) (G : Cylinder → ℝ) (z : ℝ × ℝ) : Prop where
  fibre : L.Fibre z
  agrees : ∀ᵐ y ∂ray, L.root .price (z,y) = L.continuousRoot .price G (z,y)

theorem Energy.at_price (h : L.Energy .price m G) (S : Strip D) :
    ∀ᵐ z ∂S.area, L.AtPrice G z := by
  filter_upwards [ae_mono (S.le_base P) L.fibres,ae_mono (S.le_base P)
    (Measure.ae_ae_of_ae_prod (μ := (D.model P).base) (ν := ray) h.agrees)] with z hz he
  exact ⟨hz,he⟩

theorem validLine.segment (h : L.validLine S G t)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K)
    (ax : L.AtPrice G (t,x)) (au : L.AtPrice G (t,u)) :
    ∀ᵐ y ∂ray, (L.root .price ((t,x),y)-L.root .price ((t,u),y))^2 ≤
      |x-u| * ∫ v in uIcc x u, G ((t,v),y)^2 := by
  filter_upwards [h,ax.agrees,au.agrees] with y hy h1 h2
  rw [h1,h2]
  exact Strip.segment_cost hy.1.ac (hy.1.derivative.mono fun _ hv => hv.deriv) hy.2 hx hu
end Limit

end Sequence

end
end LSV.Calibration.CIR
