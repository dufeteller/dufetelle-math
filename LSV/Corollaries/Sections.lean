/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Rate
import LSV.Interval.SectionCalculus
import Foundations.Analysis.AbsolutelyContinuousExp

/-!
# Section derivatives of the two diffusion fluxes
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

variable {J : Set ℝ} {f g F G : ℝ → ℝ} {d : Model}

theorem sec_const (J : Set ℝ) (c : ℝ) :
    SectionDerivative J (fun _ => c) (fun _ => 0) := by
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun x => hasDerivAt_const x c⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
  intro x hx y hy
  simp

theorem sec_change (h : SectionDerivative J f F) (ho : MeasurableSet J)
    (he : ∀ y ∈ J, f y = g y) (hd : ∀ y ∈ J, F y = G y) : SectionDerivative J g G := by
  obtain ⟨u,hu,ha,hb⟩ := h
  refine ⟨u,hu.trans ((ae_restrict_mem ho).mono he),ha,?_⟩
  filter_upwards [ae_restrict_mem ho,hb] with y hy h'
  rw [← hd _ hy]
  exact h'

theorem sec_sqrt_log (h : SectionDerivative J (fun y => log (f y)) F)
    (ho : MeasurableSet J) (hp : ∀ y ∈ J, 0 < f y) :
    SectionDerivative J (fun y => √(f y)) (fun y => √(f y) * (F y / 2)) := by
  obtain ⟨u,hu,ha,hb⟩ := h.mul (sec_const J (1/2))
  have he : (fun y => exp (u y)) =ᵐ[volume.restrict J] (fun y => √(f y)) := by
    filter_upwards [hu,ae_restrict_mem ho] with y hy hj
    rw [hy,sqrt_eq_rpow,Real.rpow_def_of_pos (hp y hj)]
  refine ⟨_,he,fun a h₁ b h₂ => DufetelleMath.Analysis.absolutelyContinuous_exp
    (ha a h₁ b h₂),?_⟩
  filter_upwards [he,hb] with y hy h'
  convert h'.exp using 1
  rw [hy]
  ring

/-- Derivatives of s, log V and correlation. For zero correlation
the last alternative uses zero as the derivative of correlation
and never differentiates log V in the factor direction. -/
structure Sections (d : Model) (s : Point → ℝ) where
  l : Point → ℝ
  sy : Point → ℝ
  ry : Point → ℝ
  ly : Point → ℝ
  ml : Measurable l
  ms : Measurable sy
  mr : Measurable ry
  my : Measurable ly
  price : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ y ∂volume.restrict d.I,
    SectionDerivative univ (fun x => log (d.V (t,x,y))) (fun x => l (t,x,y))
  factor : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
    SectionDerivative d.I (fun y => s (t,x,y)) (fun y => sy (t,x,y)) ∧
    ((SectionDerivative d.I (fun y => d.rho (t,x,y)) (fun y => ry (t,x,y)) ∧
      SectionDerivative d.I (fun y => log (d.V (t,x,y))) (fun y => ly (t,x,y))) ∨
      ∀ y ∈ d.I, d.rho (t,x,y) = 0 ∧ ry (t,x,y) = 0)

namespace Sections
variable (J : Sections d d.eta)

def k (w : Point) :=
  J.ry w * d.eta w + d.rho w * J.sy w + d.rho w * d.eta w * J.ly w / 2

def dirs : Directions d where
  l := J.l
  aY := fun w => 2 * d.eta w * J.sy w
  kY := fun w => J.k w * √(d.V w)
  ml := J.ml
  maY := (measurable_const.mul d.meta').mul J.ms
  mkY := by
    unfold k
    exact (((J.mr.mul d.meta').add (d.mrho.mul J.ms)).add
      (((d.mrho.mul d.meta').mul J.my).div_const 2)).mul d.mV.sqrt
  logV := J.price
  factor := by
    filter_upwards [J.factor,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    refine ⟨sec_change (hx.1.mul hx.1) d.isOpen.measurableSet
      (fun y _ => by ring) (fun y _ => by ring),?_⟩
    rcases hx.2 with ⟨hr,hl⟩|hz
    · exact sec_change ((hr.mul hx.1).mul (sec_sqrt_log hl d.isOpen.measurableSet
        (d.V_pos t ht' x))) d.isOpen.measurableSet (fun _ _ => rfl)
        (fun y _ => by unfold k; ring)
    · exact sec_change (sec_const d.I 0) d.isOpen.measurableSet
        (fun y hy => by simp [(hz y hy).1])
        (fun y hy => by simp [k,(hz y hy).1,(hz y hy).2])

theorem drift {w : Point} (hw : w ∈ d.domain) :
    J.dirs.drift w = d.b w * (d.eta w)⁻¹ - J.sy w := by
  have he : d.eta w ≠ 0 := (d.eta_pos _ hw.1 _ _ hw.2).ne'
  change (d.b w - 2*d.eta w*J.sy w / 2)/d.eta w = _
  field_simp

theorem mixed {w : Point} (hw : w ∈ d.domain) : J.dirs.mixed w = J.k w := by
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (d.V_pos _ hw.1 _ _ hw.2)).ne'

end Sections

theorem sec_sqrt : SectionDerivative (Ioi 0) Real.sqrt (fun y => 1/(2*√y)) := by
  refine ⟨_,EventuallyEq.rfl,fun a ha b hb => ?_,?_⟩
  · have hs : ContDiffOn ℝ 1 Real.sqrt (uIcc a b) := fun y hy =>
      (Real.contDiffAt_sqrt (ne_of_gt (show 0 < y from
        ordConnected_Ioi.uIcc_subset ha hb hy))).contDiffWithinAt
    exact hs.absolutelyContinuousOnInterval
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (hasDerivAt_id' y).sqrt (ne_of_gt hy)

variable {s : Point → ℝ}

/-- Passage from the sections of s to those of η = s sqrt(y). -/
def Sections.positive (J : Sections d s) (hs : Measurable s) (hI : d.I = Ioi 0)
    (he : ∀ w ∈ d.domain, d.eta w = s w * √w.2.2) : Sections d d.eta where
  l := J.l
  ry := J.ry
  ly := J.ly
  sy := fun w => J.sy w * √w.2.2 + s w * (1/(2*√w.2.2))
  ml := J.ml
  mr := J.mr
  my := J.my
  ms := by
    have hm : Measurable (fun w : Point => √w.2.2) := (measurable_snd.comp measurable_snd).sqrt
    exact (J.ms.mul hm).add (hs.mul (measurable_const.div (measurable_const.mul hm)))
  price := J.price
  factor := by
    filter_upwards [J.factor,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    have hh := sec_sqrt
    rw [← hI] at hh
    exact ⟨sec_change (hx.1.mul hh) d.isOpen.measurableSet
      (fun y hy => (he (t,x,y) ⟨ht',hy⟩).symm) (fun _ _ => rfl),hx.2⟩

end
end LSV.Interval.Corollaries
