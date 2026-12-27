/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainFields
import LSV.Calibration.CIR.LinearFamily

/-!
# Uniform Hölder data for the exact spatial averages in the first moment construction
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}


open Morrey (SmoothDate SpatialHolder Smoothed)

theorem average_smooth {f : Field} {T t r s L : ℝ} (H : V5.Elliptic f T)
    (ht : t ∈ Icc 0 T) (hr : 0 < r) (hh : SmoothDate f s L t) :
    SmoothDate (average f r) s L t := by
  obtain ⟨g,hd,hg⟩ := hh
  refine ⟨quotient f r t,derivative H hr ht,fun x y => ?_⟩
  let G (u : ℝ) := f (t,x+u)-f (t,y+u)
  have he (u : ℝ) : HasDerivAt G (g (x+u)-g (y+u)) u := by
    have hu (z : ℝ) : HasDerivAt (fun v => f (t,z+v)) (g (z+u)) u := by
      simpa only [Function.comp_def,mul_one] using!
        (hd (z+u)).comp u ((hasDerivAt_id' u).const_add z)
    exact (hu x).sub (hu y)
  have hh (u : ℝ) (hu : u ∈ Icc 0 r) : ‖g (x+u)-g (y+u)‖ ≤ L*|x-y|^s := by
    rw [Real.norm_eq_abs]
    simpa only [add_sub_add_right_eq_sub] using hg (x+u) (y+u)
  have h := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (he u).hasDerivWithinAt) hh (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  simp only [G,Real.norm_eq_abs,sub_zero,add_zero,abs_of_pos hr] at h
  rw [quotient,quotient,← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  convert h using 2
  ring

namespace Family
variable {reg : Regime} (F : Family D P μ m reg)

theorem smooth_flux {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ha : SpatialHolder D.T D.a s)
    (hm : 1 < (m:ℝ)) (hf : ∀ n, F.a n = average D.a (Flux.radius n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, Nonempty (Smoothed D.T (F.U n).F.Z.Q
      (F.U n).F.q.q (F.U n).J s m B) := by
  obtain ⟨L,hL,h⟩ := ha
  obtain ⟨B,hB,hb⟩ := Morrey.lemma_three D.H D.pos hL hs hm
  refine ⟨B,hB,fun n => hb ((D.withTarget (F.target n)).target P) ?_ ?_ (F.U n).F.q
    (F.U n).F.equation⟩
  · have hh := F.same n
    refine ⟨rfl,hh.1,hh.2.1,?_⟩
    change ((F.target n).K : ℝ).toNNReal = D.H.K
    simpa using hh.2.2
  change ∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate (F.a n) s L t
  rw [hf]
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht hu
  exact average_smooth D.H (Ioc_subset_Icc_self hu) (Flux.radius_pos n) ht

end Family

end Regularization

end
end LSV.Calibration.CIR
