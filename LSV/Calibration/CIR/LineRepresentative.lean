/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TestSections

/-!
# A common normalization for representatives on nested price and factor intervals
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Line


def constant (f g : ℝ → ℝ) :=
  ∫ u in Icc (1:ℝ) 2, f u - ∫ x in (1:ℝ)..u, g x

def rep (f g : ℝ → ℝ) (x : ℝ) := constant f g + ∫ u in (1:ℝ)..x, g u

structure Regular (f g : ℝ → ℝ) (a b : ℝ) : Prop where
  integrable : IntegrableOn g (Icc a b)
  equal : f =ᵐ[volume.restrict (Icc a b)] rep f g
  ac : AbsolutelyContinuousOnInterval (rep f g) a b
  derivative : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (rep f g) (g x) x

theorem regular {a b : ℝ} (ha : a < 1) (hb : 2 < b)
    {f g : ℝ → ℝ} (hi : IntegrableOn g (Icc a b))
    (h : ∃ H : ℝ → ℝ, f =ᵐ[volume.restrict (Ioo a b)] H ∧
      ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → H t-H s = ∫ x in s..t, g x) :
    Regular f g a b := by
  obtain ⟨H,he,hd⟩ := h
  have h₁ : (1:ℝ) ∈ Ioo a b := ⟨ha,by linarith⟩
  have hinc (x : ℝ) (hx : x ∈ Ioo a b) : H x-H 1 = ∫ y in (1:ℝ)..x, g y := by
    rcases le_total 1 x with h|h
    · exact hd _ h₁ x hx h
    rw [intervalIntegral.integral_symm,← hd _ hx _ h₁ h,neg_sub]
  have hc : constant f g = H 1 := by
    have hu : Icc (1:ℝ) 2 ⊆ Ioo a b := fun _ hz => ⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩
    refine (integral_congr_ae (g := fun _ => H 1) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono hu le_rfl) he] with x hx h'
      rw [h',← hinc x (hu hx)]
      ring
    norm_num [integral_const,Measure.real,Real.volume_Icc]
  have hab : a ≤ b := by linarith
  have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hi
  have hu : (1:ℝ) ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self h₁
  refine ⟨hi,?_,?_,?_⟩
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,he] with x hx hx'
    rw [rep,hc,hx',← hinc x hx]
    ring
  · have hh : AbsolutelyContinuousOnInterval (fun _ => constant f g) a b :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hh.add (hg.absolutelyContinuousOnInterval_intervalIntegral hu)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hg.ae_hasDerivAt_integral] with x hx h'
  exact (h' (by rwa [uIcc_of_le hab]) _ hu).const_add _

theorem rep_measurable {B : Type*} [MeasurableSpace B] {f g : B × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : B × ℝ => rep (fun x => f (z.1,x)) (fun x => g (z.1,x)) z.2) := by
  have hi : Measurable (fun z : B × ℝ => ∫ x in (1:ℝ)..z.2, g (z.1,x)) := by
    simp only [intervalIntegral,← integral_indicator measurableSet_Ioc]
    let A : Set ((B × ℝ) × ℝ) := {w | 1 < w.2 ∧ w.2 ≤ w.1.2}
    let C : Set ((B × ℝ) × ℝ) := {w | w.1.2 < w.2 ∧ w.2 ≤ 1}
    have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
    have hc : MeasurableSet C := (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    have hm : Measurable (fun w : (B × ℝ) × ℝ => g (w.1.1,w.2)) :=
      hg.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (hm.indicator ha).stronglyMeasurable.integral_prod_right'.measurable.sub
      (hm.indicator hc).stronglyMeasurable.integral_prod_right'.measurable
  exact (((hf.sub hi).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (1:ℝ) 2))).measurable.comp measurable_fst).add hi

end Line

end
end LSV.Calibration.CIR
