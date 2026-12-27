/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingTransform
import LSV.Calibration.CIR.MellinBound

/-!
# Sharp inverse threshold at positive dates and the exceptional initial date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open LSV.Interval.Clock
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {O : V5.CIRLoading.Orders F}
  {B : V5.Bounds O.potential (V5.CIRLoading.directions F)} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}


theorem inverse_moment {p : ℝ} (ht : t ∈ Ioc 0 (data F).T) (hp : 0 ≤ p) :
    Integrable (fun z => (Y F t z)^(-p)) (S.law : Measure (Paths (data F).T)) ↔ p < index F := by
  have he := (factor_transition S ht).inverse_moment hp
  have hf : Measurable (fun y : ℝ => y^(-p)) := by fun_prop
  rw [integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable,
    ← S.observe_law _ (Ioc_subset_Icc_self ht),integrable_map_measure
    (hf.comp measurable_snd).aestronglyMeasurable
      (show Measurable (observe (data F) t) from ContinuousMap.measurable_eval _).aemeasurable] at he
  exact he

theorem linear_moment (hi : O.Initial μ) (ht : t ∈ Icc 0 (data F).T) :
    Integrable (Y F t) (S.law : Measure (Paths (data F).T)) := by
  refine (S.moment (O.initial hi) ⟨t,ht⟩).1.mono' (Y_meas F t).aestronglyMeasurable ?_
  filter_upwards [S.nonexit] with z hz
  have hp : 0 < (z ⟨t,ht⟩).2 := hz _
  rw [Y,V5.Solution.observe_at ht,Real.norm_of_nonneg hp.le]
  exact O.linear hp

theorem decomposition (t : ℝ) :
    (fun z => (data F).V (t,observe (data F) t z)) =ᵐ[(S.law : Measure (Paths (data F).T))]
      (fun z => F.g₁^2*Y F t z+2*F.g₁*F.g₂+F.g₂^2*(Y F t z)⁻¹) :=
  S.nonexit.mono fun _ hz => V5.CIRLoading.decomposition F (hz _)

theorem finite_iff (hi : O.Initial μ) (ht : t ∈ Icc 0 (data F).T) (hg : 0 < F.g₂) :
    S.FiniteAt t ↔ Integrable (fun z => (Y F t z)⁻¹) (S.law : Measure (Paths (data F).T)) := by
  have ha := ((linear_moment S hi ht).const_mul (F.g₁^2)).fun_add (integrable_const (2*F.g₁*F.g₂))
  rw [V5.Solution.FiniteAt,integrable_congr (decomposition S t)]
  constructor
  · intro h
    have hu := (h.sub ha).const_mul (F.g₂^2)⁻¹
    simpa only [Pi.sub_apply,add_sub_cancel_left,inv_mul_cancel_left₀ (sq_pos_of_pos hg).ne'] using hu
  exact fun h => ha.fun_add (h.const_mul _)

theorem finite (hi : O.Initial μ) (ht : t ∈ Ioc 0 (data F).T) : S.FiniteAt t := by
  rcases F.right.eq_or_lt with he|hg
  · exact V5.CIRLoading.Orders.heston_finite S hi (Ioc_subset_Icc_self ht) he.symm
  apply (finite_iff S hi (Ioc_subset_Icc_self ht) hg).mpr
  have hh : 1 < index F := by linarith [O.pos,O.strict]
  simpa only [rpow_neg_one] using (inverse_moment S ht zero_le_one).mpr hh

theorem initial_iff (hi : O.Initial μ) (hg : 0 < F.g₂) :
    S.FiniteAt 0 ↔ Integrable (fun z => z.2⁻¹) (μ : Measure (ℝ × ℝ)) := by
  have ht := left_mem_Icc.mpr (data F).T_pos.le
  have hm : Measurable (fun z : ℝ × ℝ => z.2⁻¹) := by fun_prop
  rw [finite_iff S hi ht hg,← S.initial, integrable_map_measure hm.aestronglyMeasurable
    (ContinuousMap.measurable_eval _).aemeasurable]
  unfold Y
  rw [V5.Solution.observe_at ht]
  rfl

/-- The jointly Borel version applies to all three loadings, including reciprocal variance
with no initial inverse first moment. -/
theorem conditional (hi : O.Initial μ) (ht : t ∈ Ioc 0 (data F).T) :
    let m := (S.law : Measure (LSV.Interval.Clock.Paths (data F).T))
    let V := fun z => (data F).V (t,observe (data F) t z)
    let M := fun z => S.fixedMean (t,(observe (data F) t z).1)
    Integrable V m ∧ Integrable M m ∧
      M =ᵐ[m] m[V | MeasurableSpace.comap (fun z => (observe (data F) t z).1) inferInstance] :=
  ⟨finite S hi ht,S.fixedMean_conditional (Ioc_subset_Icc_self ht) (finite S hi ht)⟩

end Loading
end
end LSV.Calibration.CIR
