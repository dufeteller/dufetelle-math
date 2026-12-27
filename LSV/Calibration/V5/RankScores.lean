/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.RankDensity
import LSV.Interval.SliceVariation

/-!
# The uniform joint score budget on the ambient cylinder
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


def X (n : ℕ) (z : Cylinder) := Y.S z.1 +
  (F.A n).ordinary (tests φ n) (F.atPrice n z.1) z.2

def V (n : ℕ) (z : Cylinder) := (F.A n).vertical (tests φ n) (F.atPrice n z.1) z.2

def power (r : ℝ) (n : ℕ) (z : Cylinder) := |z.1.1 * F.X n z|^r + |z.1.1 * F.V n z|^r

def scoreDensity (r : ℝ) (n : ℕ) (z : Cylinder) := F.density n z * F.power r n z

private theorem section_measurable {α : Type} [MeasurableSpace α] {a : ℝ × ℝ → α}
    {u : α → ℝ → ℝ} (ha : Measurable a) (hu : Measurable (fun z : α × ℝ => u z.1 z.2)) :
    Measurable (fun z : Cylinder => u (a z.1) z.2) :=
  hu.comp ((ha.comp measurable_fst).prodMk measurable_snd)

theorem measurable_X (n : ℕ) : Measurable (F.X n) :=
  (Y.measurable.comp measurable_fst).add
    (section_measurable (u := (F.A n).ordinary (tests φ n)) (F.atPrice_measurable n)
      ((F.A n).ordinary_measurable (tests φ n)))

theorem measurable_V (n : ℕ) : Measurable (F.V n) :=
  section_measurable (u := (F.A n).vertical (tests φ n)) (F.atPrice_measurable n)
    ((F.A n).vertical_measurable (tests φ n))

theorem power_measurable (r : ℝ) (n : ℕ) : Measurable (F.power r n) :=
  let ht : Measurable (fun z : Cylinder => z.1.1) := measurable_fst.comp measurable_fst
  ((ht.mul (F.measurable_X n)).norm.pow_const r).add
    ((ht.mul (F.measurable_V n)).norm.pow_const r)

theorem power_nonneg (r : ℝ) (n : ℕ) (z : Cylinder) : 0 ≤ F.power r n z := by
  unfold power; positivity

theorem power_slice {r : ℝ} (hr : B.Allows r) (n : ℕ) :
    ∀ᵐ t ∂d.scalarModel.clock, Integrable (Model.slice (F.scoreDensity r n) t)
      d.scalarModel.plane ∧ d.scalarModel.spatialMass (F.scoreDensity r n) t =
        (F.J n).powers (tests φ n) (F.m n) r Y.S t := by
  obtain ⟨_,_,k⟩ := B.fibre_powers H hr
  filter_upwards [k,d.scalarModel.ae_clock,F.slice_powers hr n] with t kt ht hs
  change t ∈ Ioc 0 d.T at ht
  let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
  let v := (F.J n).θ (s,F.m n t)
  let A := (F.A n).atTime s
  let u := Model.slice (F.power r n) t
  let ν := (Z.Q t : Measure ℝ)
  let m := (A.joint (Z.Q t) v : Measure (ℝ × ℝ))
  have hm : (F.law n t : Measure (ℝ × ℝ)) = m := by rw [law,dite_eq_left ht]
  have he (x : ℝ) : F.atPrice n (t,x) = A.input v x := by
    simp only [atPrice,Stage.Projection.sample,Stage.Projection.parameter,Data.date_of_mem
      (show t ∈ Ioc 0 d.T from ht)]
    rfl
  have hu (x : ℝ) : (fun y => u (x,y)) = A.scorePowers (tests φ n) r (A.input v x)
      (Y.S (t,x)) := by
    simp only [u,Model.slice,power,X,V,he]
    rfl
  have hi : Integrable (fun x => ∫ y, u (x,y) ∂A.law (A.input v x)) ν := by
    apply hs.congr
    refine ae_of_all _ fun x => ?_
    change (F.A n).powerMean (tests φ n) r Y.S (F.atPrice n (t,x)) = _
    rw [he]
    exact congrArg (fun f => ∫ y, f y ∂A.law (A.input v x)) (hu x).symm
  have ha : ν ≪ volume := by
    unfold ν
    rw [← Y.q.law _ ht]
    exact withDensity_absolutelyContinuous _ _
  have hi' : Integrable u m := by
    apply (A.joint_integrable (Z.Q t) v u).mpr
    have hu' := Model.slice_measurable (F.power_measurable r n) t
    refine (integrable_prod_iff
      ((A.density_meas (Z.Q t) v).mul hu').aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ha.ae_le kt] with x hx
      have hf := (hx A (tests φ n) rfl (F.scale n) v (Y.S (t,x))).1
      rw [← hu] at hf
      refine (A.density_mul (z := A.input v x) hf).congr (ae_of_all _ fun y => ?_)
      exact congrArg (· * u (x,y)) (A.density_eq (Z.Q t) v (x,y)).symm
    refine hi.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [A.law_average]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [Pi.mul_apply,Model.slice]
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ (A.problem (Z.Q t)).density v (x,y)
      from (exp_pos _).le) (F.power_nonneg r n ((t,x),y)))]
    exact congrArg (· * u (x,y)) (A.density_eq (Z.Q t) v (x,y)).symm
  have hh : (∫ w, u w ∂m) = (F.J n).powers (tests φ n) (F.m n) r Y.S t := by
    refine (A.joint_disintegration (Z.Q t) v hi').trans ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = (F.A n).powerMean (tests φ n) r Y.S (F.atPrice n (t,x))
    rw [he]
    exact congrArg (fun f => ∫ y, f y ∂A.law (A.input v x)) (hu x)
  rw [← hm,F.slice_law n ht,Model.sliceLaw] at hi' hh
  have hme := (Model.slice_measurable (F.measurable n) t).aemeasurable (μ := d.scalarModel.plane)
  have hp (w) : 0 ≤ Model.slice (F.density n) t w := F.nonnegative _ _
  rw [integrable_withDensity_iff_integrable_smul₀' hme.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi'
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hi'
  rw [integral_withDensity_ofReal _ _ hme (ae_of_all _ hp)] at hh
  exact ⟨hi',hh⟩

theorem score_budget {r : ℝ} (hr : B.Allows r) :
    ∃ C : ℝ, ∀ n : ℕ, Integrable (F.scoreDensity r n) d.scalarModel.cylinder ∧
      (∫ z, F.scoreDensity r n z ∂d.scalarModel.cylinder) ≤ C := by
  obtain ⟨C,hC⟩ := F.powers hr
  refine ⟨C,fun n => ?_⟩
  let G := (F.J n).powers (tests φ n) (F.m n) r Y.S
  have he : d.scalarModel.clock = volume.restrict (Ioc 0 d.T) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hg : Integrable G d.scalarModel.clock := he.symm ▸ (hC n).1
  have hm : Measurable (F.scoreDensity r n) := (F.measurable n).mul (F.power_measurable r n)
  have hp (z) : 0 ≤ F.scoreDensity r n z :=
    mul_nonneg (F.nonnegative n z) (F.power_nonneg r n z)
  obtain ⟨hi,hb⟩ := Model.spatial_mass_bound hm hp hg
    ((F.power_slice hr n).mono fun _ ht => ⟨ht.1,ht.2.le⟩)
  exact ⟨hi,hb.trans (he.symm ▸ (hC n).2)⟩

end Sequence
end
end LSV.Calibration.V5
