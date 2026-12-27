/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Tightness
import LSV.Calibration.V5.ScoreRate
import LSV.ContinuousDensityProbability

/-!
# The finite-rank joint law and its disintegration
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


namespace Stage
variable (A : Stage P ι) (Q : ProbabilityMeasure ℝ) (v : ι → ℝ)

def joint : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨_,withDensity_probability _ _ (A.total Q v).1 (ae_of_all _ fun _ => (exp_pos _).le)
    (A.total Q v).2⟩

theorem joint_lives : d.Lives (A.joint Q v) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (Measure.quasiMeasurePreserving_snd (μ := (Q : Measure ℝ))).ae
    (ae_restrict_mem d.isOpen.measurableSet)

theorem joint_integral (f : ℝ × ℝ → ℝ) :
    (∫ w, f w ∂(A.joint Q v : Measure (ℝ × ℝ))) =
      ∫ w, (A.problem Q).density v w * f w ∂(A.problem Q).ν :=
  integral_withDensity_ofReal _ _ (A.density_meas Q v).aemeasurable
    (ae_of_all _ fun _ => (exp_pos _).le) f

theorem joint_integrable (f : ℝ × ℝ → ℝ) :
    Integrable f (A.joint Q v : Measure (ℝ × ℝ)) ↔
      Integrable (fun w => (A.problem Q).density v w * f w) (A.problem Q).ν := by
  have hm := (A.density_meas Q v).aemeasurable (μ := (A.problem Q).ν)
  change Integrable f ((A.problem Q).ν.withDensity (fun w =>
    ENNReal.ofReal ((A.problem Q).density v w))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (w) : 0 ≤ (A.problem Q).density v w := (exp_pos _).le
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem joint_fst : (A.joint Q v).map Prod.fst = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map_of_stronglyMeasurable measurable_fst f.continuous.stronglyMeasurable,
    A.joint_integral]
  exact (A.prescribed Q v (f.integrable _)).2

theorem joint_moment (i : ι) :
    (∫ w, A.test i w ∂(A.joint Q v : Measure (ℝ × ℝ))) = (A.problem Q).raw v i :=
  A.joint_integral Q v _

theorem joint_disintegration {f : ℝ × ℝ → ℝ}
    (hi : Integrable f (A.joint Q v : Measure (ℝ × ℝ))) :
    (∫ w, f w ∂(A.joint Q v : Measure (ℝ × ℝ))) =
      ∫ x, ∫ y, f (x,y) ∂A.law (A.input v x) ∂(Q : Measure ℝ) := by
  rw [A.joint_integral]
  refine (integral_prod _ ((A.joint_integrable Q v f).mp hi)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [A.law_average]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (· * f (x,y)) (A.density_eq Q v (x,y)))

theorem joint_potential (hL : (P.rate + 4*P.alpha)*d.T^2 ≤ A.L) :
    Integrable (fun w => P.U (A.t,w.2)) (A.joint Q v : Measure (ℝ × ℝ)) ∧
    (∫ w, P.U (A.t,w.2) ∂(A.joint Q v : Measure (ℝ × ℝ))) = A.budget v Q P.U := by
  have hi : Integrable (fun w => P.U (A.t,w.2)) (A.joint Q v : Measure (ℝ × ℝ)) := by
    apply (A.joint_integrable Q v _).mpr
    refine ((A.potential_integrable Q v hL).div_const A.L).congr (ae_of_all _ fun w => ?_)
    change (A.problem Q).density v w * (A.L * P.U (A.t,w.2)) / A.L = _
    rw [← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ A.positive.ne']
  refine ⟨hi,?_⟩
  rw [A.joint_disintegration Q v hi,budget]
  exact integral_congr_ae (ae_of_all _ fun x => (A.mean_law (Potential.lift P.U) (A.input v x)).symm)

end Stage
end
end LSV.Calibration.V5
