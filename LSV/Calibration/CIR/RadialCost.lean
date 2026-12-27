/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Powers
import LSV.Calibration.V5.Spatial

/-!
# Compact price perturbations and integrated radial costs at positive dates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

theorem outside (v : ι → ℝ) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ x ∉ K, ∀ t : Ioi (0:ℝ),
      A.slice (t,v,x) = A.slice (t,0,0) := by
  let φ := V5.spatial A.test v 1
  refine ⟨_,IsCompact.image φ.property.2 continuous_fst,fun x hx t => ?_⟩
  have he (y : ℝ) : A.z v x y = 0 := by
    have hh : φ (x,y) = 0 := by
      by_contra h
      exact hx ⟨(x,y),subset_tsupport _ h,rfl⟩
    simpa only [φ,V5.spatial_apply,div_one,z] using hh
  simp [slice,he,show ∀ y, A.z 0 0 y = 0 by simp [z]]

variable {α b : ℝ} (ha : α < A.P.ν) (hb : 0 < b)

include ha hb

theorem continuous_cost :
    Continuous (fun w : Inputs ι => (A.slice w).total α b) := by
  have hh (w : Inputs ι) := ((A.slice w).radial ha hb).2
  simp_rw [hh]
  apply continuous_iff_continuousAt.mpr
  intro w
  have he := A.variation w
  have hp := A.P.positive
  exact (continuousAt_const.add (he.moment (show 0 < A.P.ν + -α by linarith))).add
    (he.moment (show 0 < A.P.ν + b by positivity))

theorem radial_integrable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) :
    Integrable (fun x => (A.slice (t,v,x)).total α b) (Q : Measure ℝ) := by
  obtain ⟨K,hK,h⟩ := A.outside v
  have hc : Continuous (fun x => (A.slice (t,v,x)).total α b) :=
    (A.continuous_cost ha hb).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable
    (max B ‖(A.slice (t,0,0)).total α b‖) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · exact (hB _ hx).trans (le_max_left _ _)
  rw [h x hx t]
  exact le_max_right _ _

end Stage

end
end LSV.Calibration.CIR
