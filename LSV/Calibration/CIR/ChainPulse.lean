/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicEquations

/-!
# Evaluating the distributional chain rule on a differentiable test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_pos radius_le)
variable {P Q B S E U F G R J ψ η : Field} {α β φ : ℝ → ℝ}

variable {χ A W : Field}


structure Pulse (c d K L : ℝ) (ψ η χ : Field) : Prop where
  pos : 0 < K
  test : Cutoff c d K L ψ
  time : Cutoff c d K L η
  dt : ∀ᵐ y : ℝ, TimeTest c d (fun t => ψ (t,y)) (fun t => η (t,y))
  dx : ∀ t ∈ Icc c d, ∀ x, HasDerivAt (row ψ t) (χ (t,x)) x
  meas : Measurable χ
  bound : ∀ t ∈ Icc c d, ∀ x, |χ (t,x)| ≤ L
  zero : ∀ t ∈ Icc c d, ∀ x, K < |x| → χ (t,x) = 0

def Witness (c d : ℝ) (α : ℝ → ℝ) (B A W : Field) :=
  ∀ᵐ t ∂spanTime c d, ∀ᵐ x, α (B (t,x)) = A (t,x) ∧
    HasDerivAt (fun y => α (B (t,y))) (W (t,x)) x

def tested (ψ η χ U F R : Field) (z : ℝ × ℝ) :=
  η z*U z+(ψ z*R z-χ z*F z)

theorem bounded_integral (hm : Measurable ψ)
    (hb : ∀ t ∈ Icc c d, ∀ x, |ψ (t,x)| ≤ L) (hi : Integrable U (area c d)) :
    Integrable (fun z => ψ z*U z) (area c d) := by
  refine hi.bdd_mul hm.aestronglyMeasurable (c := L) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Icc (a := c) (b := d)))] with z hz
  exact hb _ hz _

theorem Pulse.integrable (H : Pulse c d K L ψ η χ)
    (hu : Integrable U (area c d)) (hf : Integrable F (area c d)) (hr : Integrable R (area c d)) :
    Integrable (tested ψ η χ U F R) (area c d) :=
  (bounded_integral H.time.meas H.time.bdd hu).add
    ((bounded_integral H.test.meas H.test.bdd hr).sub (bounded_integral H.meas H.bound hf))

theorem Witness.eval (h : Witness c d α B A W)
    (hi : Integrable (fun z => ψ z*(A z*U z)) (area c d)) :
    value c d ψ α B U = ∫ z, ψ z*(A z*U z) ∂area c d := by
  rw [value,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx.1,mul_assoc]

theorem Witness.gradient (h : Witness c d α B A W) (H : Pulse c d K L ψ η χ)
    (hi : Integrable (fun z => χ z*(A z*F z)+ψ z*(W z*F z)) (area c d)) :
    Chain.gradient c d K ψ α B F =
      ∫ z, χ z*(A z*F z)+ψ z*(W z*F z) ∂area c d := by
  rw [Chain.gradient,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t ht he
  rw [line,← integral_indicator (show MeasurableSet (box K) from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  by_cases hs : x ∈ box K
  · rw [indicator_of_mem hs]
    have hd := ((H.dx t he x).mul hx.2).deriv
    erw [hd,hx.1]
    simp only [row]
    ring
  have hh : K < |x| := by
    by_contra! h'
    exact hs (abs_le.mp (h'.trans (by linarith : K ≤ K+1)))
  rw [indicator_of_notMem hs,H.zero t he x hh,H.test.zero t he x hh]
  ring


def component (ψ η χ A W U F R : Field) (z : ℝ × ℝ) :=
  η z*(A z*U z)+(ψ z*(A z*R z)-(χ z*(A z*F z)+ψ z*(W z*F z)))

theorem Witness.evaluate (h : Witness c d α B A W) (H : Pulse c d K L ψ η χ)
    (hu : Integrable (fun z => A z*U z) (area c d))
    (hf : Integrable (fun z => A z*F z) (area c d))
    (hr : Integrable (fun z => A z*R z) (area c d))
    (hw : Integrable (fun z => W z*F z) (area c d)) :
    Integrable (component ψ η χ A W U F R) (area c d) ∧
    action c d K ψ η α B U F R = ∫ z, component ψ η χ A W U F R z ∂area c d := by
  have hi := bounded_integral H.time.meas H.time.bdd hu
  have hj := bounded_integral H.test.meas H.test.bdd hr
  have hk := (bounded_integral H.meas H.bound hf).fun_add
    (bounded_integral H.test.meas H.test.bdd hw)
  refine ⟨hi.add (hj.sub hk),?_⟩
  rw [action,h.eval hi,h.eval hj,h.gradient H hk,← integral_sub hj hk]
  exact (integral_add hi (hj.sub hk)).symm

end Chain
end
end LSV.Calibration.CIR
