/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ParabolicBox

/-!
# Translation and derivative costs for spatial increments
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {f g : Field} {r R h : ℝ}

theorem integrate (hf : Bdd f) (r : ℝ) :
    (∫ z in box r, f z) = ∫ t in time r, ∫ x in space r, f (t,x) :=
  setIntegral_prod f (hf.on_box r)

theorem shifted_energy (hf : Bdd f) (hr : 0 < r) (hs : 0 ≤ h) (hh : r+h ≤ R) :
    energy r (shift h f) ≤ energy R f := by
  let S := Icc (-r+h) (r+h)
  have he : energy r (shift h f) = ∫ z in time r ×ˢ S, (f z)^2 := by
    have hi : IntegrableOn (fun z => (f z)^2) (time r ×ˢ S) (volume.prod volume) :=
      (hf.sq.on_box R).mono_set (prod_mono (Icc_subset_Icc_left (by linarith : -R ≤ -r))
        (Icc_subset_Icc (by linarith) hh))
    unfold energy
    rw [integrate (hf.translate h).sq]
    erw [setIntegral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (∫ x in Icc (-r) r, f (t,x+h)^2) = ∫ x in Icc (-r+h) (r+h), f (t,x)^2
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_comp_add_right (fun x => f (t,x)^2),
      intervalIntegral.integral_of_le (by linarith : -r+h ≤ r+h),← integral_Icc_eq_integral_Ioc]
  rw [he]
  apply setIntegral_mono_set (hf.sq.on_box R) (ae_of_all _ fun _ => sq_nonneg _)
  exact ae_of_all _ fun _ hz => prod_mono (Icc_subset_Icc_left (by linarith : -R ≤ -r))
    (Icc_subset_Icc (by linarith : -R ≤ -r+h) hh) hz

theorem sub_energy (hf : Bdd f) (hg : Bdd g) (r : ℝ) :
    energy r (fun z => f z-g z) ≤ 2*(energy r f + energy r g) := by
  have hi := hf.sq.on_box r
  have hj := hg.sq.on_box r
  have he := integral_mono_ae ((hf.sub hg).sq.on_box r) ((hi.fun_add hj).const_mul 2)
    (ae_of_all _ fun z => show (f z-g z)^2 ≤ 2*(f z^2+g z^2) by nlinarith [sq_nonneg (f z+g z)])
  rw [integral_const_mul,integral_add hi hj] at he
  exact he

theorem cut_energy (hf : Bdd f) (hr : 0 < r) (hs : 0 ≤ h) (hh : r+h ≤ R) :
    energy r (cut h f) ≤ 4 * energy R f := by
  refine (sub_energy hf (hf.translate h) r).trans ?_
  linarith [hf.energy_mono (by linarith : r ≤ R),shifted_energy hf hr hs hh]

def Flow.increment (U : Flow) (b h : ℝ) : Flow where
  u z := cut h U.u z - -(h*b)
  g := cut h U.g
  v := cut h U.v
  p := cut h U.p
  bu := (U.bu.diff h).center (-(h*b))
  bg := U.bg.diff h
  bv := U.bv.diff h
  bp := U.bp.diff h
  cg := U.cg.sub (U.cg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  cp t := (U.cp t).sub ((U.cp t).comp (continuous_id.add continuous_const))
  dx t x := ((U.dx t x).sub ((U.dx t (x+h)).comp_add_const x h)).sub_const _
  dv t x := (U.dv t x).sub ((U.dv t (x+h)).comp_add_const x h)
  dt a ha b' hb x := by
    unfold cut shift
    rw [intervalIntegral.integral_sub (U.bp.vertical x a b') (U.bp.vertical (x+h) a b'),
      ← U.dt a ha b' hb x,← U.dt a ha b' hb (x+h)]
    ring

theorem Flow.increment_sq (U : Flow) (b : ℝ) (hh : 0 ≤ h) (z : ℝ × ℝ) :
    (U.increment b h).u z ^ 2 ≤ h * ∫ s in Icc 0 h, (shift s (centered b U.g) z)^2 := by
  let f (s : ℝ) := U.u (z.1,z.2+s) - s*b
  let G (s : ℝ) := shift s (centered b U.g) z
  have hg : Continuous G :=
    (U.cg.comp (continuous_const.prodMk (continuous_const.add continuous_id))).sub continuous_const
  have hd (s : ℝ) : HasDerivAt f (G s) s := by
    have hx := (U.dx z.1 (z.2+s)).comp s ((hasDerivAt_id' s).const_add z.2)
    have ht := hx.sub ((hasDerivAt_id' s).mul_const b)
    simpa [f,G,shift,centered,Function.comp_def,add_comm,Pi.sub_def] using ht
  have he : (∫ s in Icc 0 h, G s) = -(U.increment b h).u z := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hg.intervalIntegrable _ _)]
    simp only [increment,cut,shift,f]
    ring_nf
  have hu := square_integral_le_mass_mul_square (volume.restrict (Icc 0 h)) G
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ((hg.pow 2).integrableOn_Icc))
  rw [he,neg_sq,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hh] at hu
  exact hu

theorem Flow.increment_energy (U : Flow) (b : ℝ) (hr : 0 < r) (hs : 0 ≤ h) (hh : r+h ≤ R) :
    energy r (U.increment b h).u ≤ h^2 * energy R (centered b U.g) := by
  let G (z : (ℝ × ℝ) × ℝ) := (shift z.2 (centered b U.g) z.1)^2
  have hc : Continuous G := ((U.cg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))).sub continuous_const).pow 2
  have hi : Integrable G ((volume.restrict (box r)).prod (volume.restrict (Icc 0 h))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact ((box_compact r).prod isCompact_Icc)
  have he := integral_mono_ae ((U.increment b h).bu.sq.on_box r)
    (hi.integral_prod_left.const_mul h) (ae_of_all _ (U.increment_sq b hs))
  rw [integral_const_mul,← integral_prod G hi,integral_prod_symm G hi] at he
  refine he.trans ?_
  have h₁ := integral_mono_ae hi.integral_prod_right
    (integrable_const (energy R (centered b U.g)))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hh' =>
      shifted_energy (U.bg.center b) hr hh'.1 (show r+s ≤ R by linarith [hh'.2]))
  rw [integral_const, Measure.real, Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hs,smul_eq_mul] at h₁
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hs

end
end LSV.Calibration.V5.Parabolic
