/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EnergyOnStrip
import LSV.Calibration.CIR.EdgeLimit

/-!
# Vertical profiles of the limiting conditional densities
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


variable {L}
theorem Energy.profiles (h : L.Energy .factor .plain G) (S : Strip D) :
    ∀ᵐ z ∂S.area, ∃ B : Profile P.ν,
      B.u =ᵐ[ray] (fun y => L.conditional (z,y)) ∧ B.M = mean L.p z ∧
      B.I = ∫ y, 4*y^P.ν*G (z,y)^2 ∂ray := by
  filter_upwards [ae_mono (S.le_base P) L.fibres,ae_mono (S.le_base P) h.lines,
    ae_mono (S.le_base P) h.sections,(h.plain_vertical S).prod_right_ae]
      with z hz hlines hs hi
  let f (y : ℝ) := L.continuousRoot .factor G (z,y)
  let d (y : ℝ) := G (z,y)
  have ha (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
      AbsolutelyContinuousOnInterval f a b := by
    rcases le_total a b with hab|hab
    · exact (hlines _ ha _ hb hab).ac
    exact (hlines _ hb _ ha hab).ac.symm
  have hc : ContinuousOn f (Ioi 0) := by
    intro y hy
    have hp : 0 < y := hy
    exact (((ha _ (half_pos hp) (y+1) (by linarith)).continuousOn).continuousAt
      (by rw [uIcc_of_le (by linarith : y/2 ≤ y+1)]
          exact Icc_mem_nhds (half_lt_self hp) (by linarith))).continuousWithinAt
  have he : ∀ᵐ y ∂ray, L.root .factor (z,y) = f y ∧ HasDerivAt f (d y) y := hs
  have hn : ∀ y > 0, 0 ≤ f y := by
    have hh : (fun y => |f y|) =ᵐ[ray] f := by
      filter_upwards [he] with y hy
      rw [← hy.1]
      exact abs_of_nonneg (Real.sqrt_nonneg _)
    intro y hy
    exact abs_eq_self.mp (Measure.eqOn_of_ae_eq hh hc.abs hc
      (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) (show y ∈ Ioi 0 from hy))
  have hu : (fun y => y^(P.ν-1)*f y^2) =ᵐ[ray] (fun y => L.conditional (z,y)) := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with y hy hp
    rw [← hy.1,hz.vertical y hp]
  have hv : (fun y => y^P.ν*f y^2) =ᵐ[ray] (fun y => y*L.conditional (z,y)) := by
    filter_upwards [hu,ae_restrict_mem measurableSet_Ioi] with y hy hp
    have hp' : 0 < y := hp
    rw [← hy,Real.rpow_sub_one hp'.ne']
    field_simp
  let B : Profile P.ν := ⟨P.positive,f,d,h.measurable_rep.comp (measurable_const.prodMk measurable_id),
    h.weak.measurable.comp (measurable_const.prodMk measurable_id),hn,ha,
    he.mono (fun _ hy => hy.2),hz.density.congr hu.symm,(integral_congr_ae hu).trans hz.mass,
    hz.moment.congr hv.symm,hi⟩
  exact ⟨B,hu,(integral_congr_ae hv).trans hz.average,rfl⟩
end Limit

end Sequence

end
end LSV.Calibration.CIR
