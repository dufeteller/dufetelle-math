/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ParabolicScaling

/-!
# Controlling the defect of freezing an x-Lipschitz coefficient
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


structure Controlled (m M L B : ℝ) (U : Flow) (A : Field) : Prop where
  positive : 0 < m
  lip_nonneg : 0 ≤ L
  bound_nonneg : 0 ≤ B
  measurable : Bdd A
  diffusion : ∀ z ∈ box 1, A z ∈ Icc m M
  lip : ∀ t ∈ time 1, ∀ x ∈ space 1, ∀ y ∈ space 1, |A (t,x)-A (t,y)| ≤ L*|x-y|
  height : ∀ z ∈ box 1, |U.u z| ≤ B
  force : ∀ z ∈ box 1, |U.error A z| ≤ B

variable {m M L B r : ℝ} {U : Flow} {A f : Field} {z : Pt}

theorem box_budget (hf : Bdd f) (h : ∀ z ∈ box 1, |f z| ≤ B) :
    energy 1 f ≤ 2*B^2 := by
  have hc : volume.real (box 1) = 2 := by
    simpa only [cylinder,one_pow,mul_one,box] using cylinder_mass one_pos
  have : IsFiniteMeasure (volume.restrict (box 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (box_compact 1).measure_lt_top⟩
  have he := integral_mono_ae (hf.sq.on_box 1) (integrable_const (B^2))
    ((ae_restrict_mem (box_compact 1).measurableSet).mono fun z hz =>
      sq_le_sq.mpr ((h z hz).trans (le_abs_self B)))
  rw [setIntegral_const,hc,smul_eq_mul] at he
  exact he

def coarse (m M : ℝ) := 8 * interior m M (1/2) 1

theorem coarse_pos (hm : 0 < m) (M : ℝ) : 0 < coarse m M :=
  mul_pos (by norm_num) (interior_pos hm M (by norm_num) (by norm_num))

namespace Controlled

variable (H : Controlled m M L B U A)
include H

theorem local_energy (hz : z ∈ cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/4) :
    localCost z r U.g ≤ coarse m M * r * B^2 := by
  let R := 2*r
  have hp : 0 < R := by unfold R; positivity
  have hp' : R ≤ 1/2 := by unfold R; linarith
  let W := U.zoomed hz hp hp'
  let a := A ∘ zoom z R
  have ha : Bdd a := H.measurable.comp (zoom_cont z R).measurable
  have hs (w : Pt) (hw : w ∈ box 1) := center_mem hz hp hp' (zoom_mem z hp hw)
  have hc := W.caccioppoli H.positive (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
    le_rfl ha (fun w hw => H.diffusion _ (hs w hw))
  have hu : energy 1 W.u ≤ 2*(B/R)^2 := by
    apply box_budget W.bu
    intro w hw
    change |1/R * U.u (zoom z R w)| ≤ B/R
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/R),one_div,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (H.height _ (hs w hw)) hp.le
  have he : energy 1 (W.error a) ≤ 2*B^2 := by
    apply box_budget (W.error_bdd ha)
    intro w hw
    change |1*U.v (zoom z R w) - A (zoom z R w) * (1*U.g (zoom z R w))| ≤ _
    rw [one_mul,one_mul]
    exact H.force _ (hs w hw)
  have hk : mass (1/2) W.g ≤ energy (1/2) W.g :=
    setIntegral_mono_set (W.bg.sq.on_box _) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hw => cylinder_box (by norm_num) le_rfl hw)
  have hl := interior_pos H.positive M (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hb : B^2 ≤ (B/R)^2 := by gcongr; exact H.bound_nonneg; exact le_div_self H.bound_nonneg hp (by linarith)
  have h₁ := (hk.trans hc).trans (mul_le_mul_of_nonneg_left
    (show energy 1 W.u + energy 1 (W.error a) ≤ 4*(B/R)^2 by linarith) hl.le)
  have h₂ : localCost z r U.g = R^3 * mass (1/2) W.g := by
    have hh := zoom_cost z hp (by norm_num : (0:ℝ) < 1/2) U.cg
    rw [show R * (1/2) = r by unfold R; ring,← U.zoomed_g hz hp hp'] at hh
    exact hh
  rw [h₂]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R^3)).trans_eq ?_
  unfold R coarse
  field_simp
  ring

theorem freeze (hz : z ∈ cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/4) :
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
      W.error (frozen a) w ^ 2 ≤ 2*(B^2+(L*r)^2*W.g w^2) := by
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
    have h₁ : U.error A x ^ 2 ≤ B^2 :=
      sq_le_sq.mpr ((H.force x hu).trans (le_abs_self B))
    have h₂ : (A x - a w.1)^2 ≤ (L*r)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (W.g w)),
      sq_nonneg (U.error A x - (A x-a w.1)*W.g w)]
  have hc : volume.real (box 1) = 2 := by
    simpa only [cylinder,one_pow,mul_one,box] using cylinder_mass one_pos
  have : IsFiniteMeasure (volume.restrict (box 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (box_compact 1).measure_lt_top⟩
  have hi := (W.bg.sq.on_box 1).const_mul ((L*r)^2)
  have he := integral_mono_ae ((W.error_bdd ha).sq.on_box 1)
    (((integrable_const (B^2)).fun_add hi).const_mul 2)
    ((ae_restrict_mem (box_compact 1).measurableSet).mono hh)
  rw [integral_const_mul,integral_add (integrable_const _) hi,setIntegral_const,hc,smul_eq_mul,
    integral_const_mul] at he
  have hg := H.local_energy hz hr hr'
  rw [unit_cost _ hr U.cg,← U.zoomed_g hz hr hp] at hg
  have hd : r^2 * energy 1 W.g ≤ coarse m M * B^2 := by
    apply le_of_mul_le_mul_left _ hr
    change r^3*energy 1 W.g ≤ coarse m M*r*B^2 at hg
    linarith only [hg]
  refine he.trans ?_
  change 2*(2*B^2 + (L*r)^2*energy 1 W.g) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg L)]

end Controlled
end
end LSV.Calibration.V5.Parabolic
