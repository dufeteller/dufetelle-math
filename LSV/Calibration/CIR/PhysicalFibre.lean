/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootRepresentative
import LSV.Calibration.CIR.OccupationCost

/-!
# The conditional probability and its size-biased root on a common full set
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


def conditional (L : F.Limit) (w : Cylinder) := L.p w / F.q.q w.1

theorem conditional_measurable : Measurable L.conditional :=
  L.measurable.div (F.q.measurable.comp measurable_fst)

structure Fibre (L : F.Limit) (z : ℝ × ℝ) : Prop where
  positive : 0 < F.q.q z
  nonnegative : ∀ y, 0 ≤ L.conditional (z,y)
  density : Integrable (fun y => L.conditional (z,y)) ray
  mass : (∫ y, L.conditional (z,y) ∂ray) = 1
  moment : Integrable (fun y => y * L.conditional (z,y)) ray
  average : (∫ y, y * L.conditional (z,y) ∂ray) = mean L.p z
  vertical : ∀ y > 0, y^(P.ν-1) * L.root .factor (z,y)^2 = L.conditional (z,y)
  horizontal : ∀ᵐ y ∂ray, L.root .price (z,y)^2 = y * L.conditional (z,y) / mean L.p z

theorem fibres : ∀ᵐ z ∂(D.model P).base, L.Fibre z := by
  filter_upwards [L.marginal_eq,L.identify.1,L.density.1.prod_right_ae,
    L.weighted_density.1.prod_right_ae,dates D P,Measure.ae_ae_of_ae_prod L.identify.2]
    with z hq hm hi hv ht hh
  have hp : 0 < F.q.q z := F.q.positive _ ht _
  have he : (fun y => y * L.conditional (z,y)) =
      (fun y => y * L.p (z,y) / F.q.q z) := funext fun _ => (mul_div_assoc ..).symm
  refine ⟨hp,fun y => div_nonneg (L.nonnegative _) hp.le,
    hi.div_const (F.q.q z),?_,?_,?_,?_,?_⟩
  · simp only [conditional,integral_div]
    exact (congrArg (· / F.q.q z) hq).trans (div_self hp.ne')
  · rw [he]
    exact hv.div_const (F.q.q z)
  · rw [he,integral_div]
    exact hm.symm
  · intro y hy
    change y^(P.ν-1) * (√(L.p (z,y) / (F.q.q z * y^(P.ν-1))))^2 = L.p (z,y)/F.q.q z
    rw [sq_sqrt (div_nonneg (L.nonnegative _) (by positivity))]
    have hpos : 0 < y^(P.ν-1) := by positivity
    field_simp
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioi] with y hy hy'
  change y*L.p (z,y)/mean L.p z = tilted L.p (z,y) at hy
  change (√(tilted L.p (z,y)/(F.q.q z * 1)))^2 = y*(L.p (z,y)/F.q.q z)/mean L.p z
  have hy₀ : 0 < y := hy'
  have ha := mean_pos L.p z
  rw [← hy,mul_one,sq_sqrt (by have := L.nonnegative (z,y); positivity)]
  ring

variable {L}
theorem Fibre.biased (h : L.Fibre z) :
    Integrable (fun y => L.root .price (z,y)^2) ray ∧
    (∫ y, L.root .price (z,y)^2 ∂ray) = 1 := by
  refine ⟨(h.moment.div_const (mean L.p z)).congr (EventuallyEq.symm h.horizontal),?_⟩
  rw [integral_congr_ae h.horizontal,integral_div,h.average,div_self (mean_pos _ _).ne']

end Limit

end Sequence

end
end LSV.Calibration.CIR
