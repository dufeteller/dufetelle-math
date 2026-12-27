/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSquare

/-!
# Freezing the spatial coefficient under mean-square control
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Regular
theorem freeze (H : Regular m M L U A) (h : Budget (data U A) z r B) (hz : z ∈ V5.Parabolic.cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/4) :
    ∃ a : ℝ → ℝ, Bdd (frozen a) ∧ (∀ t ∈ time 1, a t ∈ Icc m M) ∧
      energy 1 ((U.zoomed hz hr (by linarith)).error (frozen a)) ≤
        (4+2*L^2*coarse m M)*B^2 := by
  have hp : r ≤ 1/2 := by linarith
  let W := U.zoomed hz hr hp
  let a := fun t => A (z.1+r^2*t,z.2)
  have ha : Bdd (frozen a) :=
    H.measurable.comp (p := fun w => (z.1+r^2*w.1,z.2)) (by fun_prop)
  have hs (w : Pt) (hw : w ∈ box 1) := center_mem hz hr hp (zoom_mem z hr hw)
  have h₀ (t : ℝ) (ht : t ∈ time 1) : (z.1+r^2*t,z.2) ∈ box 1 := by
    simpa [zoom] using hs (t,0) ⟨ht,by simp [space]⟩
  refine ⟨a,ha,fun t ht => H.diffusion _ (h₀ t ht),?_⟩
  have hL := H.lip_nonneg
  have hh (w : Pt) (hw : w ∈ box 1) :
      W.error (frozen a) w ^ 2 ≤ 2*((U.error A ∘ zoom z r) w^2+(L*r)^2*W.g w^2) := by
    let x := zoom z r w
    have hu := hs w hw
    have hx : |A x - a w.1| ≤ L*r := by
      refine (H.lip x.1 hu.1 x.2 hu.2 z.2 (h₀ _ hw.1).2).trans ?_
      change L*|z.2+r*w.2-z.2| ≤ L*r
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le (abs_le.mpr hw.2)) hL
    have he : W.error (frozen a) w = U.error A x + (A x - a w.1)*W.g w := by
      change 1*U.v x - a w.1*(1*U.g x) = U.v x - A x*U.g x + (A x - a w.1)*(1*U.g x)
      ring
    rw [he]
    change _ ≤ 2*(U.error A x ^ 2 + _)
    have h₂ : (A x - a w.1)^2 ≤ (L*r)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (W.g w)),
      sq_nonneg (U.error A x - (A x-a w.1)*W.g w)]
  have hx := (U.error_bdd H.measurable).comp (zoom_cont z r).measurable
  have hh' := h.scaled (U.error_bdd H.measurable) (data_bdd U H.measurable)
    (fun _ => le_add_of_nonneg_left (abs_nonneg _)) hr ⟨le_rfl,hp⟩
  have hi := (W.bg.sq.on_box 1).const_mul ((L*r)^2)
  have he := integral_mono_ae ((W.error_bdd ha).sq.on_box 1)
    (((hx.sq.on_box 1).fun_add hi).const_mul 2)
    ((ae_restrict_mem (box_compact 1).measurableSet).mono hh)
  rw [integral_const_mul,integral_add (hx.sq.on_box 1) hi,
    integral_const_mul] at he
  have hg := H.local_energy h hz hr hr'
  rw [unit_cost _ hr U.cg,← U.zoomed_g hz hr hp] at hg
  have hd : r^2 * energy 1 W.g ≤ coarse m M * B^2 := by
    apply le_of_mul_le_mul_left _ hr
    change r^3*energy 1 W.g ≤ coarse m M*r*B^2 at hg
    linarith only [hg]
  refine he.trans ?_
  change 2*(energy 1 (U.error A ∘ zoom z r) + (L*r)^2*energy 1 W.g) ≤ _
  linarith only [hh',mul_le_mul_of_nonneg_left hd (sq_nonneg L)]

end Regular

end InteriorLp

end
end LSV.Calibration.CIR
