/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Entropy

/-!
# Integrate the conditional entropy and the potential against the prescribed law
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

theorem u_measurable : Measurable (fun z : Inputs ι × ℝ => (A.slice z.1).u z.2) := by
  have hw := A.U.mode.measurable
  have hu := A.U.measurable
  have hp := A.continuous_psi
  have hl := A.continuous_L
  have hz := A.continuous_z
  change Measurable (fun z : Inputs ι × ℝ => (A.slice z.1).L *
    (z.2^(A.P.ν-1)*exp ((A.z z.1.2.1 z.1.2.2 z.2-A.U.U z.2-(A.slice z.1).psi)/
      (z.1.1.val*A.U.mode.w z.2))))
  exact (hl.measurable.comp measurable_fst).mul ((measurable_snd.pow_const _).mul
    (continuous_exp.measurable.comp (((hz.measurable.sub (hu.comp measurable_snd)).sub
      (hp.measurable.comp measurable_fst)).div
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul
        (hw.comp measurable_snd)))))

theorem potential_measurable : Measurable A.potential := by
  have hm := A.u_measurable.mul ((A.U.measurable.comp measurable_snd).div_const 2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

theorem potential_nonneg (w : Inputs ι) : 0 ≤ A.potential w := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  exact mul_nonneg ((A.slice w).u_pos hy).le (by linarith [A.U.growth y hy.le])

variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem cost_integrable : Integrable (fun x => A.potential (t,v,x)) (Q : Measure ℝ) := by
  obtain ⟨K,h⟩ := A.psi_lower t.val ‖v‖
  refine Integrable.of_bound (A.potential_measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (A.cap v - K + ∫ y, majorant A.P.ν t.val y ∂ray) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (A.potential_nonneg _)]
  exact (A.potential_bound (t,v,x) le_rfl).trans
    (add_le_add (sub_le_sub le_rfl (h _ le_rfl le_rfl)) le_rfl)

theorem work_integrable : Integrable (fun x => A.work (t,v,x)) (Q : Measure ℝ) :=
  (integrable_finsetSum _ (fun i _ =>
    (A.feature_integrable Q t v i).const_mul (v i))).sub (A.psi_integrable Q t v)

theorem total_work : (∫ x, A.work (t,v,x) ∂(Q : Measure ℝ)) =
    (∑ i, v i*A.raw Q t v i) - A.Z Q t v := by
  have hi (i : ι) := (A.feature_integrable Q t v i).const_mul (v i)
  simp only [work]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hi i) (A.psi_integrable Q t v),
    integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul,raw,Z]

theorem total_entropy_integrable :
    Integrable (fun x => A.entropy (t,v,x)) (Q : Measure ℝ) := by
  refine (((A.work_integrable Q t v).sub ((A.cost_integrable Q t v).const_mul 2)).const_mul
    t.val⁻¹).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  rw [A.work_split,add_sub_cancel_right,inv_mul_cancel_left₀ (show 0 < t.val from t.2).ne']

def E := ∫ x, A.entropy (t,v,x) ∂(Q : Measure ℝ)
def cost := 2 * ∫ x, A.potential (t,v,x) ∂(Q : Measure ℝ)

theorem cost_nonneg : 0 ≤ A.cost Q t v :=
  mul_nonneg two_pos.le (integral_nonneg (fun _ => A.potential_nonneg _))

theorem total_split : (∫ x, A.work (t,v,x) ∂(Q : Measure ℝ)) =
    t.val*A.E Q t v + A.cost Q t v := by
  simp only [A.work_split]
  rw [integral_add ((A.total_entropy_integrable Q t v).const_mul _)
    ((A.cost_integrable Q t v).const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem total_lower {T : ℝ} (ht : t.val ≤ T) :
    A.cost Q t v/2 ≤ (∫ x, A.work (t,v,x) ∂(Q : Measure ℝ)) +
      ∫ y, majorant A.P.ν T y ∂ray := by
  let c := ∫ y, majorant A.P.ν T y ∂ray
  have hi := A.work_integrable Q t v
  have he := integral_mono (A.cost_integrable Q t v) (hi.add (integrable_const c))
    (fun x => A.work_lower (t,v,x) ht)
  simp only [Pi.add_apply,integral_add hi (integrable_const c),integral_const,
    probReal_univ,one_smul] at he
  rw [cost,mul_div_cancel_left₀ _ two_ne_zero]
  exact he

end Stage

end
end LSV.Calibration.CIR
