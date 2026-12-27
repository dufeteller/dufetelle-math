/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Campanato

/-!
# Change of scale in backward cylinders
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


abbrev Pt := ℝ × ℝ

def zoom (z : Pt) (r : ℝ) (w : Pt) := (z.1+r^2*w.1,z.2+r*w.2)
def rect (z : Pt) (r : ℝ) := Icc (z.1-r^2) z.1 ×ˢ Icc (z.2-r) (z.2+r)
def localCost (z : Pt) (r : ℝ) (f : Field) := ∫ w in rect z r, f w^2

variable {f : Field} {z : Pt} {r R : ℝ}

theorem zoom_cont (z : Pt) (r : ℝ) : Continuous (zoom z r) := by unfold zoom; fun_prop

theorem rect_compact (z : Pt) (r : ℝ) : IsCompact (rect z r) :=
  isCompact_Icc.prod isCompact_Icc

theorem rect_measure (z : Pt) (hr : 0 < r) : volume.real (rect z r) = 2*r^3 := by
  change (volume.prod volume).real (rect z r) = _
  rw [rect,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,max_eq_left
    (by nlinarith : 0 ≤ z.1 - (z.1-r^2)),max_eq_left (by linarith : 0 ≤ z.2+r-(z.2-r))]
  ring

theorem rect_mono (z : Pt) (hr : 0 < r) (h : r ≤ R) : rect z r ⊆ rect z R :=
  prod_mono (Icc_subset_Icc_left (by nlinarith)) (Icc_subset_Icc (by linarith) (by linarith))

theorem zoom_mem (z : Pt) (hr : 0 < r) {w : Pt} (hw : w ∈ box 1) : zoom z r w ∈ rect z r := by
  simp only [zoom,rect,mem_prod,mem_Icc]
  exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left hw.1.1 (sq_nonneg r)],
    by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hw.1.2]⟩,
    by nlinarith [hw.2.1],by nlinarith [hw.2.2]⟩

theorem zoom_integral (z : Pt) (hr : 0 < r) (hR : 0 < R) (hf : Continuous f) :
    (∫ w in rect z (r*R), f w) = r^3 * ∫ w in cylinder R, f (zoom z r w) := by
  have hi : IntegrableOn f (rect z (r*R)) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (rect_compact z (r*R))
  have hj : IntegrableOn (fun w => f (zoom z r w)) (cylinder R) (volume.prod volume) :=
    (hf.comp (zoom_cont z r)).continuousOn.integrableOn_compact (cylinder_compact R)
  have he (t : ℝ) :
      r * (∫ x in space R, f (zoom z r (t,x))) =
        ∫ x in Icc (z.2-r*R) (z.2+r*R), f (z.1+r^2*t,x) := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := -R) (b := R)
      (fun x => f (z.1+r^2*t,x)) r z.2
    rw [mul_neg,← sub_eq_add_neg,smul_eq_mul,intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le (by nlinarith : z.2-r*R ≤ z.2+r*R),
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h
    exact h
  erw [setIntegral_prod _ hi,setIntegral_prod _ hj]
  rw [show r^3 = r^2*r by ring,mul_assoc,← integral_const_mul]
  simp_rw [he]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := -(R^2)) (b := 0)
    (fun t => ∫ x in Icc (z.2-r*R) (z.2+r*R), f (t,x)) (r^2) z.1
  rw [mul_neg,← sub_eq_add_neg,mul_zero,add_zero,← mul_pow,smul_eq_mul,
    intervalIntegral.integral_of_le (neg_nonpos.mpr (sq_nonneg R)),
    intervalIntegral.integral_of_le (sub_le_self _ (sq_nonneg _)),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h
  exact h.symm

theorem zoom_cost (z : Pt) (hr : 0 < r) (hR : 0 < R) (hf : Continuous f) :
    localCost z (r*R) f = r^3 * mass R (f ∘ zoom z r) :=
  zoom_integral z hr hR (hf.pow 2)

theorem unit_cost (z : Pt) (hr : 0 < r) (hf : Continuous f) :
    localCost z r f = r^3 * energy 1 (f ∘ zoom z r) := by
  have he := zoom_cost z hr one_pos hf
  simpa only [mul_one,energy,box,mass,cylinder,one_pow] using he

theorem localCost_mono (z : Pt) (hf : Continuous f) (hr : 0 < r) (hh : r ≤ R) :
    localCost z r f ≤ localCost z R f :=
  setIntegral_mono_set ((hf.pow 2).continuousOn.integrableOn_compact (rect_compact z R))
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hz => rect_mono z hr hh hz)

/-- Scaling with an independent amplitude. The factor 1/r in the
amplitude keeps the spatial derivative invariant when c = 1. -/
def rescale (z : Pt) (hr : 0 < r) (c : ℝ)
    {u g v p : Field} (bu : Bdd u) (bg : Bdd g) (bv : Bdd v) (bp : Bdd p)
    (cg : Continuous g) (cp : ∀ t, Continuous (fun x => p (t,x)))
    (dx : ∀ t x, HasDerivAt (fun y => u (t,y)) (g (t,x)) x)
    (dv : ∀ t x, HasDerivAt (fun y => v (t,y)) (p (t,x)) x)
    (dt : ∀ s ∈ Icc (z.1-r^2) z.1, ∀ t ∈ Icc (z.1-r^2) z.1, ∀ x,
      u (t,x) - u (s,x) = ∫ w in s..t, p (w,x)) : Flow where
  u w := (c/r)*u (zoom z r w)
  g w := c*g (zoom z r w)
  v w := c*v (zoom z r w)
  p w := (c*r)*p (zoom z r w)
  bu := (Bdd.const _).mul (bu.comp (zoom_cont z r).measurable)
  bg := (Bdd.const _).mul (bg.comp (zoom_cont z r).measurable)
  bv := (Bdd.const _).mul (bv.comp (zoom_cont z r).measurable)
  bp := (Bdd.const _).mul (bp.comp (zoom_cont z r).measurable)
  cg := continuous_const.mul (cg.comp (zoom_cont z r))
  cp t := continuous_const.mul ((cp (z.1+r^2*t)).comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  dx t x := by
    have H := ((dx (z.1+r^2*t) (z.2+r*x)).comp x
      (((hasDerivAt_id' x).const_mul r).const_add z.2)).const_mul (c/r)
    convert H using 1
    · rfl
    · unfold zoom
      field_simp
  dv t x := by
    have H := ((dv (z.1+r^2*t) (z.2+r*x)).comp x
      (((hasDerivAt_id' x).const_mul r).const_add z.2)).const_mul c
    convert H using 1
    · rfl
    · unfold zoom
      ring
  dt s hs t ht x := by
    have h (u : ℝ) (hu : u ∈ time 1) : z.1+r^2*u ∈ Icc (z.1-r^2) z.1 :=
      (zoom_mem z hr (w := (u,0)) ⟨hu,by simp [space]⟩).1
    simp only [zoom]
    rw [← mul_sub,dt _ (h s hs) _ (h t ht) (z.2+r*x),
      ← intervalIntegral.smul_integral_comp_add_mul (fun w => p (w,z.2+r*x)) (r^2) z.1,
      smul_eq_mul,intervalIntegral.integral_const_mul]
    field_simp

theorem center_mem (hz : z ∈ cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/2) :
    rect z r ⊆ box 1 := by
  apply Set.prod_mono
  · exact Icc_subset_Icc (by nlinarith [hz.1.1]) hz.1.2
  exact Icc_subset_Icc (by linarith [hz.2.1]) (by linarith [hz.2.2])

def Flow.zoomed (U : Flow) (hz : z ∈ cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/2) : Flow :=
  rescale z hr 1 U.bu U.bg U.bv U.bp U.cg U.cp U.dx U.dv
    (fun s hs t ht => U.dt s ⟨by nlinarith [hs.1,hz.1.1],hs.2.trans hz.1.2⟩
      t ⟨by nlinarith [ht.1,hz.1.1],ht.2.trans hz.1.2⟩)

theorem Flow.zoomed_g (U : Flow) (hz : z ∈ cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/2) :
    (U.zoomed hz hr hr').g = U.g ∘ zoom z r := by
  funext w
  exact one_mul _

end
end LSV.Calibration.V5.Parabolic
