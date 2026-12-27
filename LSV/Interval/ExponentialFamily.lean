/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FluxLimit
import LSV.Interval.ConditionalBounds
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exponential families on a physical factor interval

At a fixed time and log price the exponent is z - a U. For the weighted
entropy approximation, z is the linear combination of price-factor tests
divided by t² and a is L/t². Only bounded Borel tests are used here.
All integrability and positivity statements follow from the model data.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

instance (d : Model) : NeZero d.factor := by
  constructor
  intro h
  have hp := d.isOpen.measure_pos (volume : Measure ℝ) ⟨d.anchor,d.anchor_mem⟩
  rw [← Measure.restrict_apply_univ, show (volume : Measure ℝ).restrict d.I = 0 from h] at hp
  simp at hp

variable {d : Model} {P : Potential d}

theorem Model.ae_factor (d : Model) : ∀ᵐ y ∂d.factor, y ∈ d.I :=
  ae_restrict_mem d.isOpen.measurableSet

/-- The factor distribution of an exponential approximation, before
choosing the parameters by the moment equations. -/
structure Fibre (P : Potential d) where
  t : ℝ
  ht : t ∈ Icc 0 d.T
  a : ℝ
  ha : 0 < a
  z : ℝ → ℝ
  mz : Measurable z
  bounded : ∃ K : ℝ, ∀ y ∈ d.I, |z y| ≤ K

namespace Fibre

variable (f : Fibre P)

def exponent (y : ℝ) := f.z y - f.a * P.U (f.t,y)
def Z := ∫ y, exp (f.exponent y) ∂d.factor
def u (y : ℝ) := exp (f.exponent y) / f.Z
def law := d.factor.tilted f.exponent

theorem measurable_exponent : Measurable f.exponent :=
  f.mz.sub (measurable_const.mul (P.mU.comp (measurable_const.prodMk measurable_id)))

/-- The exponential still has a Gaussian majorant after multiplication
by exp (a U / 2). The bound is uniform over bounded families of tests. -/
theorem gaussian_bound {K : ℝ} (hK : ∀ y ∈ d.I, |f.z y| ≤ K)
    {y : ℝ} (hy : y ∈ d.I) :
    exp (f.exponent y) * exp (f.a / 2 * P.U (f.t,y)) ≤
      exp K * exp (-(f.a / 2 * P.c) * y^2) := by
  rw [← exp_add, ← exp_add, exp_le_exp, exponent]
  have h := mul_le_mul_of_nonneg_left (P.lower _ f.ht _ hy) (half_pos f.ha).le
  linarith [(le_abs_self _).trans (hK y hy), f.ha]

theorem integrable_extra :
    Integrable (fun y => exp (f.exponent y) * exp (f.a / 2 * P.U (f.t,y))) d.factor := by
  obtain ⟨K,hK⟩ := f.bounded
  have hg := integrable_exp_neg_mul_sq (mul_pos (half_pos f.ha) P.c_pos)
  have hi : Integrable (fun y => exp K * exp (-(f.a / 2 * P.c) * y^2)) d.factor :=
    (hg.const_mul _).integrableOn
  have hU : Measurable (fun y => P.U (f.t,y)) :=
    P.mU.comp (measurable_const.prodMk measurable_id)
  apply hi.mono' (f.measurable_exponent.exp.mul (measurable_const.mul hU).exp).aestronglyMeasurable
  filter_upwards [d.ae_factor] with y hy
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (exp_pos _)).le]
  exact f.gaussian_bound hK hy

theorem integrable_exp : Integrable (fun y => exp (f.exponent y)) d.factor := by
  apply f.integrable_extra.mono' f.measurable_exponent.exp.aestronglyMeasurable
  filter_upwards [d.ae_factor] with y hy
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact le_mul_of_one_le_right (exp_pos _).le
    (one_le_exp_iff.mpr (mul_pos (half_pos f.ha) (P.pos f.ht hy)).le)

theorem Z_pos : 0 < f.Z := integral_exp_pos f.integrable_exp

theorem u_pos (y : ℝ) : 0 < f.u y := div_pos (exp_pos _) f.Z_pos

theorem measurable_u : Measurable f.u := f.measurable_exponent.exp.div_const _

theorem integrable_u : Integrable f.u d.factor := f.integrable_exp.div_const _

theorem mass : (∫ y, f.u y ∂d.factor) = 1 := by
  unfold u
  rw [integral_div]
  exact div_self f.Z_pos.ne'

instance : IsProbabilityMeasure f.law := isProbabilityMeasure_tilted f.integrable_exp

theorem ac : f.law ≪ d.factor := tilted_absolutelyContinuous _ _

theorem supported : ∀ᵐ y ∂f.law, y ∈ d.I := f.ac.ae_le d.ae_factor

theorem average (g : ℝ → ℝ) :
    (∫ y, g y ∂f.law) = ∫ y, f.u y * g y ∂d.factor := integral_tilted _ _

theorem integrable_mul {g : ℝ → ℝ} (hg : Integrable g f.law) :
    Integrable (fun y => f.u y * g y) d.factor := by
  have hi := (integrable_tilted_iff f.integrable_exp g).mp hg
  simp only [smul_eq_mul] at hi
  simpa only [u,div_mul_eq_mul_div] using hi.div_const f.Z

theorem integrable_R : Integrable (fun y => P.R (f.t,y)) f.law := by
  obtain ⟨A,hA,h⟩ := P.envelope _ (half_pos f.ha)
  apply (integrable_tilted_iff f.integrable_exp _).mpr
  have hR : Measurable (fun y => P.R (f.t,y)) :=
    P.mR.comp (measurable_const.prodMk measurable_id)
  apply (f.integrable_extra.const_mul A).mono'
    (f.measurable_exponent.exp.mul hR).aestronglyMeasurable
  filter_upwards [d.ae_factor] with y hy
  change ‖exp (f.exponent y) * P.R (f.t,y)‖ ≤ A * (exp (f.exponent y) * exp (f.a / 2 * P.U (f.t,y)))
  rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (P.R_pos f.ht hy)).le]
  rw [mul_left_comm A]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hb := h _ f.ht _ hy
  linarith [abs_nonneg (P.Ut (f.t,y)), abs_nonneg (P.Uy (f.t,y)), abs_nonneg (P.Uyy (f.t,y))]

theorem integrable_U : Integrable (fun y => P.U (f.t,y)) f.law := by
  have hU : Measurable (fun y => P.U (f.t,y)) :=
    P.mU.comp (measurable_const.prodMk measurable_id)
  apply f.integrable_R.mono' hU.aestronglyMeasurable
  filter_upwards [f.supported] with y hy
  rw [Real.norm_of_nonneg (P.pos f.ht hy).le]
  exact P.upper _ f.ht _ hy

theorem integrable_z : Integrable f.z f.law := by
  obtain ⟨K,hK⟩ := f.bounded
  exact (integrable_const K).mono' f.mz.aestronglyMeasurable
    (f.supported.mono fun y hy => (Real.norm_eq_abs _).le.trans (hK y hy))

theorem log_u (y : ℝ) : log (f.u y) = f.z y - f.a * P.U (f.t,y) - log f.Z := by
  rw [u,log_div (exp_pos _).ne' f.Z_pos.ne',log_exp,exponent]

theorem integrable_log : Integrable (fun y => log (f.u y)) f.law := by
  simp_rw [f.log_u]
  exact (f.integrable_z.sub (f.integrable_U.const_mul _)).sub (integrable_const _)

/-- The calibrated conditional variance is well-defined and has exactly
unit mean at every price, before solving the finite equations. -/
theorem calibrated {D : Directions d} (B : Bounds P D) (x : ℝ) :
    Integrable (d.fibre f.t x) f.law ∧ 0 < d.mean f.t x f.law ∧
    (∫ y, d.weight f.t x f.law y ∂f.law) = 1 := by
  obtain ⟨_,_,h⟩ := B.normalized_moments B.h B.one_lt B.lt_max
  obtain ⟨hi,_,hp,hw,_⟩ := h _ f.ht x f.law inferInstance f.supported f.integrable_R
  exact ⟨hi,hp,hw⟩

end Fibre

end
end LSV.Interval
