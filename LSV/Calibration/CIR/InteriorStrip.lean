/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorLocal

/-!
# Scaling the equation on a subrectangle of a strip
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

variable {S : Set Pt} {D F : Field} {δ C : ℝ}

variable {W : Strip S}


theorem projected (hr : 0 < r) (hs : rect z r ⊆ S) (ht : t ∈ Icc (z.1-r^2) z.1) :
    t ∈ Prod.fst '' S :=
  ⟨(t,z.2),hs ⟨ht,by dsimp; constructor <;> linarith⟩,rfl⟩

def shrink (W : Strip S) (hr : 0 < r) (hs : rect z r ⊆ S) : Flow :=
  rescale z hr 1 W.bu W.bg W.bv W.bp W.cg W.cp W.dx W.dv
    (fun s hu t hv => W.dt s (projected hr hs hu) t (projected hr hs hv))

theorem Local.scaled (h : Local m M L K W A D F) (hr : 0 < r) (hs : rect z r ⊆ S) :
    Regular m M (L*r) (shrink W hr hs) (A ∘ zoom z r) := by
  refine ⟨h.pos,mul_nonneg h.lip_nonneg hr.le,h.coeff.comp (zoom_cont z r).measurable,
    fun w hw => h.diffusion _ (hs (zoom_mem z hr hw)),?_⟩
  intro t ht x hx y hy
  have ha := hs (zoom_mem z hr (w := (t,x)) ⟨ht,hx⟩)
  have hb := hs (zoom_mem z hr (w := (t,y)) ⟨ht,hy⟩)
  have he := h.lip (z.1+r^2*t) (z.2+r*x) ha (z.2+r*y) hb
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr,← mul_assoc] at he
  exact he

theorem Local.equation (h : Local m M L K W A D F) (hr : 0 < r) (hu : r ≤ 1)
    (hs : rect z r ⊆ S) :
    Equation K (shrink W hr hs) (A ∘ zoom z r) (fun w => r*D (zoom z r w)) (F ∘ zoom z r) := by
  intro w hw
  obtain ⟨hd,hv⟩ := h.flux _ (hs (zoom_mem z hr hw))
  constructor
  · rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hd
  simp only [shrink,rescale,Function.comp_apply,one_mul,hv]
  field_simp

theorem zoom_norm (z : Pt) (hr : 0 < r) (hf : Bdd f) (hp : 0 ≤ p) :
    moment (rect z r) f p = r^3*moment (box 1) (f ∘ zoom z r) p := by
  have he := zoom_bdd z hr one_pos (power_bdd hf hp)
  rw [mul_one,show V5.Parabolic.cylinder 1 = box 1 by simp [V5.Parabolic.cylinder,box]] at he
  exact he

theorem shrink_norm (W : Strip S) (hr : 0 < r) (hs : rect z r ⊆ S) (hp : 0 ≤ p) :
    r^3*moment (box 1) (shrink W hr hs).u p =
      (1/r)^p*moment (rect z r) W.u p := by
  rw [zoom_norm _ hr W.bu hp]
  simp only [moment,shrink,rescale,Function.comp_apply,abs_mul,
    abs_of_pos (by positivity : 0 < 1/r),mul_rpow (by positivity : 0 ≤ 1/r) (abs_nonneg _),
    integral_const_mul]
  ring

def origin (z : Pt) (r : ℝ) : Pt := (z.1,z.2-r/8)

theorem shift_zoom (z : Pt) (r : ℝ) (w : Pt) :
    zoom (origin z r) r (zoom (0,1/8) (1/16) w) = zoom z (r*(1/16)) w := by
  ext <;> simp only [origin,zoom] <;> ring

theorem window_norm (W : Strip S) (hr : 0 < r) (hs : rect (origin z r) r ⊆ S) (hp : 0 ≤ p) :
    moment (rect z (r*(1/16))) W.g p =
      r^3*moment Dual.window (shrink W hr hs).g p := by
  have hk : 0 < (1:ℝ)/16 := by norm_num
  have hg := zoom_norm z (mul_pos hr hk) W.bg hp
  rw [hg,Dual.window,zoom_norm _ hk (shrink W hr hs).bg hp]
  simp only [moment,shrink,rescale,Function.comp_apply,one_mul,shift_zoom,mul_pow]
  ring

end InteriorLp

end
end LSV.Calibration.CIR
