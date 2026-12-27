/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.RankScores
import LSV.Calibration.V5.RankSections

/-!
# Spatial integration by parts of the zero extensions of the joint densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


open LSV.Interval (testDx testDy integrable_test SpatialVariation score_variation)

variable (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T)
  (hq : SectionDerivative univ (fun x => Y.q.q (t,x)) (fun x => Y.q.q (t,x)*Y.S (t,x)))

include ht hq in
theorem price_section (y : ℝ) :
    SectionDerivative univ (fun x => F.density n ((t,x),y))
      (fun x => F.density n ((t,x),y) * F.X n ((t,x),y)) := by
  let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
  let v := (F.J n).θ (s,F.m n t)
  let A := (F.A n).atTime s
  have ha := A.price_density_section (tests φ n) (F.test n) v y
  have he (x : ℝ) : F.density n ((t,x),y) = Y.q.q (t,x)*A.density (A.input v x) y := by
    simp only [density,indicator,mem_ofPred_eq,ht,ite_true,atPrice,Stage.Projection.sample,
      Stage.Projection.parameter,Data.date_of_mem ht]
    rfl
  refine (hq.mul ha).replace (ae_of_all _ fun x => (he x).symm) (ae_of_all _ fun x => ?_)
  dsimp only
  have hu (x : ℝ) : F.X n ((t,x),y) =
      Y.S (t,x) + A.ordinary (tests φ n) (A.input v x) y := by
    simp only [X,atPrice,Stage.Projection.sample,Stage.Projection.parameter,Data.date_of_mem ht]
    rfl
  rw [he,hu]
  ring

include ht in
theorem factor_section (x : ℝ) (g : smoothCompactTests) :
    (∫ y in d.I, F.density n ((t,x),y) * F.V n ((t,x),y) * g (x,y)) =
      -(∫ y in d.I, F.density n ((t,x),y) * testDy g (x,y)) := by
  let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
  let v := (F.J n).θ (s,F.m n t)
  let A := (F.A n).atTime s
  have he := A.factor_test (tests φ n) (F.test n) v (F.scale n) x g
  simp only [density,indicator,mem_ofPred_eq,ht,ite_true,V,atPrice,Stage.Projection.sample,
    Stage.Projection.parameter,Data.date_of_mem ht,mul_assoc,integral_const_mul]
  simp only [mul_assoc] at he
  exact (congrArg (Y.q.q (t,x) * ·) he).trans (mul_neg _ _)

include ht hq in
theorem weak_price
    (hi : Integrable (Model.slice (fun z => F.density n z * F.X n z) t) d.scalarModel.plane)
    (g : smoothCompactTests) :
    (∫ z, d.scalarModel.extended (fun w => F.density n w * F.X n w) (t,z) * g z) =
      -(∫ z, d.scalarModel.extended (F.density n) (t,z) * testDx g z) := by
  have hp := (F.joint_slice n ht).1
  rw [Model.extended_average,Model.extended_average,integral_prod_symm _ (integrable_test hi g),
    integral_prod_symm _ (integrable_test hp (testDx g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => (F.price_section n ht hq y).test_x g y)

include ht in
theorem weak_factor
    (hi : Integrable (Model.slice (fun z => F.density n z * F.V n z) t) d.scalarModel.plane)
    (g : smoothCompactTests) :
    (∫ z, d.scalarModel.extended (fun w => F.density n w * F.V n w) (t,z) * g z) =
      -(∫ z, d.scalarModel.extended (F.density n) (t,z) * testDy g z) := by
  have hp := (F.joint_slice n ht).1
  rw [Model.extended_average,Model.extended_average,integral_prod _ (integrable_test hi g),
    integral_prod _ (integrable_test hp (testDy g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => F.factor_section n ht x g)

include ht hq in
theorem slice_variation {r : ℝ} (hr : 1 < r)
    (hs : Integrable (Model.slice (F.scoreDensity r n) t) d.scalarModel.plane) :
    SpatialVariation (fun z => d.scalarModel.extended (F.density n) (t,z)) t
      (2 + d.scalarModel.spatialMass (F.scoreDensity r n) t) := by
  let p := F.density n
  let X := fun z => p z * F.X n z
  let Y := fun z => p z * F.V n z
  obtain ⟨hi,hm⟩ := F.joint_slice n ht
  obtain ⟨hx,hy,hb⟩ := score_variation ht.1 hr
    (p := Model.slice p t) (fun _ => F.nonnegative _ _) hi hm
    (Model.slice_measurable (F.measurable_X n) t)
    (Model.slice_measurable (F.measurable_V n) t) hs
  have hx' : Integrable (Model.slice X t) d.scalarModel.plane := hx
  have hy' : Integrable (Model.slice Y t) d.scalarModel.plane := hy
  refine ⟨fun z => d.scalarModel.extended X (t,z),fun z => d.scalarModel.extended Y (t,z),
    (Model.extended_slice hi).1,(Model.extended_slice hx').1,(Model.extended_slice hy').1,
    F.weak_price n ht hq hx',F.weak_factor n ht hy',?_⟩
  rw [(Model.extended_slice hx').2,(Model.extended_slice hy').2]
  exact hb

def variationBound : Prop := ∃ C : ℝ, ∀ n : ℕ, ∃ G : ℝ → ℝ,
  Integrable G d.scalarModel.clock ∧ (∫ t, G t ∂d.scalarModel.clock) ≤ C ∧
  ∀ᵐ t ∂d.scalarModel.clock, SpatialVariation (fun z => d.scalarModel.extended (F.density n) (t,z)) t (G t)

theorem variation_of_scores {r : ℝ} (hr : B.Allows r) :
    F.variationBound := by
  obtain ⟨C,hC⟩ := F.score_budget hr
  refine ⟨(∫ _ : ℝ, (2:ℝ) ∂d.scalarModel.clock) + C,fun n => ?_⟩
  let G := fun t => 2 + d.scalarModel.spatialMass (F.scoreDensity r n) t
  obtain ⟨hi,he⟩ := Model.spatial_mass_integral (hC n).1
  refine ⟨G,(integrable_const _).fun_add hi,?_,?_⟩
  · unfold G
    rw [integral_add (integrable_const _) hi,he]
    exact add_le_add_right (hC n).2 _
  filter_upwards [d.scalarModel.slice_integrable (hC n).1,d.scalarModel.ae_clock,Y.sections] with t hs ht hq
  exact F.slice_variation n ht hq hr.1 hs

end Sequence
end
end LSV.Calibration.V5
