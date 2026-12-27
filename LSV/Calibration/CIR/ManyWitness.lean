/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyLaw

/-!
# Evaluating a single coefficient of the multidimensional rule
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {P : ι → Field} {Q S E U F G R J ψ η : Field} {α β φ : (ι → ℝ) → ℝ}
  {B : ℝ × ℝ → ι → ℝ}

variable {χ A W : Field}

def Witness (c d : ℝ) (α : (ι → ℝ) → ℝ) (B : ℝ × ℝ → ι → ℝ) (A W : Field) :=
  ∀ᵐ t ∂spanTime c d, ∀ᵐ x, α (B (t,x)) = A (t,x) ∧
    HasDerivAt (fun y => α (B (t,y))) (W (t,x)) x

omit [Fintype ι] in
theorem Witness.eval (h : Witness c d α B A W)
    (hi : Integrable (fun z => ψ z*(A z*U z)) (area c d)) :
    value c d ψ α B U = ∫ z, ψ z*(A z*U z) ∂area c d := by
  rw [value,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx.1,mul_assoc]

omit [Fintype ι] in
theorem Witness.gradient (h : Witness c d α B A W) (H : Pulse c d K L ψ η χ)
    (hi : Integrable (fun z => χ z*(A z*F z)+ψ z*(W z*F z)) (area c d)) :
    Many.gradient c d K ψ α B F =
      ∫ z, χ z*(A z*F z)+ψ z*(W z*F z) ∂area c d := by
  rw [Many.gradient,integral_prod _ hi]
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


omit [Fintype ι] in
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


end Chain.Many
end
end LSV.Calibration.CIR
