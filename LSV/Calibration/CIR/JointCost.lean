/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Joint

/-!
# Fibre integration and the potential of the finite-rank joint law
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

variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem joint_nonnegative_integral {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hp : ∀ x y, 0 < y → 0 ≤ f (x,y))
    (hf : ∀ x, Integrable (fun y => (A.slice (t,v,x)).u y*f (x,y)) ray)
    (hi : Integrable (fun x => ∫ y, (A.slice (t,v,x)).u y*f (x,y) ∂ray) (Q : Measure ℝ)) :
    Integrable f (A.joint Q t v : Measure (ℝ × ℝ)) ∧
    (∫ z, f z ∂(A.joint Q t v : Measure (ℝ × ℝ))) =
      ∫ x, ∫ y, (A.slice (t,v,x)).u y*f (x,y) ∂ray ∂(Q : Measure ℝ) := by
  suffices hh : Integrable f (A.joint Q t v : Measure (ℝ × ℝ)) from
    ⟨hh,A.joint_integral Q t v hh⟩
  apply (A.joint_integrable Q t v f).mpr
  refine (integrable_prod_iff ((A.fibre_measurable t v).mul hm).aestronglyMeasurable).mpr
    ⟨ae_of_all _ hf,hi.congr (ae_of_all _ fun x => integral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (Real.norm_of_nonneg (mul_nonneg ((A.slice (t,v,x)).u_pos hy).le (hp x y hy))).symm

theorem joint_potential :
    Integrable (fun z => A.U.U z.2) (A.joint Q t v : Measure (ℝ × ℝ)) ∧
    (∫ z, A.U.U z.2 ∂(A.joint Q t v : Measure (ℝ × ℝ))) = A.cost Q t v := by
  have he (x : ℝ) : (∫ y, (A.slice (t,v,x)).u y*A.U.U y ∂ray) =
      2*A.potential (t,v,x) := by
    rw [potential,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have hi : Integrable (fun x => ∫ y, (A.slice (t,v,x)).u y*A.U.U y ∂ray) (Q : Measure ℝ) := by
    simp_rw [he]
    exact (A.cost_integrable Q t v).const_mul _
  have hf (x : ℝ) : Integrable (fun y => (A.slice (t,v,x)).u y*A.U.U y) ray :=
    ((A.potential_integrable (t,v,x)).const_mul 2).congr (ae_of_all _ fun _ => by ring)
  have hh := A.joint_nonnegative_integral Q t v (f := fun z => A.U.U z.2)
    (A.U.measurable.comp measurable_snd)
    (fun x y hy => (add_nonneg zero_le_one hy.le).trans (A.U.growth y hy.le)) hf hi
  simp_rw [he,integral_const_mul] at hh
  exact hh

end Stage

end
end LSV.Calibration.CIR
