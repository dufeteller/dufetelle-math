/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.GridDensitySpaceTime
import LSV.PlanarAdjointGaussianRescaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Integration over one periodic rectangle is unchanged by translating
the source point of a periodic Euler step. -/

open MeasureTheory Set

noncomputable section

namespace LSV

/-- Translation of a continuous periodic integrand on the physical
rectangle leaves its integral unchanged. -/
theorem periodic_rectangle_integral_translate
    {Lx Ly : ℝ} (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hp : PeriodicXY F Lx Ly) (v : ℝ × ℝ) :
    (∫ x, F (x+v) ∂rectangleMeasure Lx Ly) = ∫ x, F x ∂rectangleMeasure Lx Ly := by
  let Rx := volume.restrict (Icc 0 Lx)
  let Ry := volume.restrict (Icc 0 Ly)
  have hi : Integrable F (Rx.prod Ry) := by
    dsimp only [Rx,Ry]
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hs : Integrable (fun x : ℝ × ℝ => F (x+v)) (Rx.prod Ry) := by
    dsimp only [Rx,Ry]
    rw [Measure.prod_restrict]
    exact (hF.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  change (∫ x, F (x+v) ∂Rx.prod Ry) = ∫ x, F x ∂Rx.prod Ry
  rw [integral_prod _ hs,integral_prod F hi]
  have hcircle (g : ℝ → ℝ) (L δ : ℝ) (hL : 0 ≤ L) (hp : Function.Periodic g L) :
      (∫ x in Icc 0 L, g (x+δ)) = ∫ x in Icc 0 L, g x := by
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL]
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm L δ]
    simpa only [zero_add] using hp.intervalIntegral_add_eq δ 0
  have he (x : ℝ) :
      (∫ y : ℝ, F ((x,y)+v) ∂Ry) = ∫ y : ℝ, F (x+v.1,y) ∂Ry :=
    hcircle (fun y => F (x+v.1,y)) Ly v.2 hy (hp.2 (x+v.1))
  simp_rw [he]
  exact hcircle (fun x => ∫ y : ℝ, F (x,y) ∂Ry) Lx v.1 hx (fun x => by
    simp only
    exact integral_congr_ae (ae_of_all _ (fun y => hp.1 y x)))

/-- Duality on a periodic cell for an Euler innovation profile.
The source point in the adjoint is the translated preimage of the destination. -/
theorem periodic_rectangle_innovation_duality
    {Lx Ly : ℝ} (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (φ : (ℝ × ℝ) → ℝ)
    (hF : ∀ z, Continuous (fun x => F x z))
    (hper : ∀ z, PeriodicXY (fun x => F x z) Lx Ly)
    (hφ : Continuous φ) (hφp : PeriodicXY φ Lx Ly) (r : ℝ)
    (hS : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2 * φ (w.1+r • w.2))
      ((rectangleMeasure Lx Ly).prod volume))
    (hD : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F (w.1-r • w.2) w.2 * φ w.1)
      ((rectangleMeasure Lx Ly).prod volume)) :
    (∫ x, ∫ z, F x z * φ (x+r • z) ∂volume ∂rectangleMeasure Lx Ly) =
    ∫ x, (∫ z, F (x-r • z) z ∂volume) * φ x ∂rectangleMeasure Lx Ly := by
  calc
    _ = ∫ z, ∫ x, F x z * φ (x+r • z) ∂rectangleMeasure Lx Ly ∂volume :=
      integral_integral_swap hS
    _ = ∫ z, ∫ x, F (x-r • z) z * φ x ∂rectangleMeasure Lx Ly ∂volume := by
      apply integral_congr_ae (ae_of_all _ _)
      intro z
      let g := fun x => F (x-r • z) z * φ x
      have hg : Continuous g := ((hF z).comp (continuous_id.sub continuous_const)).mul hφ
      have hgp : PeriodicXY g Lx Ly := by
        refine ⟨fun y x => ?_,fun x y => ?_⟩
        · change F ((x+Lx,y)-r • z) z * φ (x+Lx,y) = F ((x,y)-r • z) z * φ (x,y)
          have hf : F ((x+Lx,y)-r • z) z = F ((x,y)-r • z) z := by
            change F (x+Lx-r*z.1,y-r*z.2) z = F (x-r*z.1,y-r*z.2) z
            rw [show x+Lx-r*z.1 = x-r*z.1+Lx by ring]
            exact (hper z).1 (y-r*z.2) (x-r*z.1)
          exact congrArg₂ (· * ·) hf (hφp.1 y x)
        · change F ((x,y+Ly)-r • z) z * φ (x,y+Ly) = F ((x,y)-r • z) z * φ (x,y)
          have hf : F ((x,y+Ly)-r • z) z = F ((x,y)-r • z) z := by
            change F (x-r*z.1,y+Ly-r*z.2) z = F (x-r*z.1,y-r*z.2) z
            rw [show y+Ly-r*z.2 = y-r*z.2+Ly by ring]
            exact (hper z).2 (x-r*z.1) (y-r*z.2)
          exact congrArg₂ (· * ·) hf (hφp.2 x y)
      have H := periodic_rectangle_integral_translate hx hy g hg hgp (r • z)
      simpa [g] using H
    _ = ∫ x, ∫ z, F (x-r • z) z * φ x ∂volume ∂rectangleMeasure Lx Ly :=
      (integral_integral_swap hD).symm
    _ = _ := integral_congr_ae (ae_of_all _ (fun x => integral_mul_const (φ x) _))


/-- Duality transfers an adjoint density defect to a local error for
every bounded continuous periodic test. -/
theorem periodic_rectangle_weak_error
    {Lx Ly : ℝ} (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (hper : ∀ z, PeriodicXY (fun x => F x z) Lx Ly)
    (r : ℝ) (g : ℝ × ℝ → ℝ)
    (hg : Integrable g (rectangleMeasure Lx Ly))
    (E : (ℝ × ℝ) → ℝ) (hE : Integrable E volume)
    (hFE : ∀ x z, ‖F x z‖ ≤ E z)
    (D : ℝ × ℝ → ℝ) (hD : Integrable D (rectangleMeasure Lx Ly))
    (hDef : ∀ x, (∫ z, F (x-r • z) z) - g x = D x)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hφp : PeriodicXY φ Lx Ly)
    (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    |(∫ x, ∫ z, F x z * φ (x+r • z) ∂volume ∂rectangleMeasure Lx Ly) -
      (∫ x, g x*φ x ∂rectangleMeasure Lx Ly)| ≤ B*∫ x, |D x| ∂rectangleMeasure Lx Ly := by
  let μ := rectangleMeasure Lx Ly
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hE₀ (z : ℝ × ℝ) : 0 ≤ E z := (norm_nonneg _).trans (hFE 0 z)
  have hS : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2 * φ (w.1+r • w.2)) (μ.prod volume) := by
    refine ((hE.comp_snd μ).mul_const B).mono' (hF.mul (hφ.comp (by fun_prop))).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      rw [norm_mul]
      exact mul_le_mul (hFE z.1 z.2) (hB _) (norm_nonneg _) (hE₀ _))
  have hT : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F (w.1-r • w.2) w.2 * φ w.1) (μ.prod volume) := by
    have hc : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F (w.1-r • w.2) w.2 * φ w.1) :=
      (hF.comp (show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.1-r • w.2,w.2)) by fun_prop)).mul
        (hφ.comp continuous_fst)
    refine ((hE.comp_snd μ).mul_const B).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      rw [norm_mul]
      exact mul_le_mul (hFE _ _) (hB _) (norm_nonneg _) (hE₀ _))
  rw [periodic_rectangle_innovation_duality hx hy F φ
    (fun z => hF.comp (continuous_id.prodMk continuous_const)) hper hφ hφp r hS hT]
  have hi : Integrable (fun x => (∫ z, F (x-r • z) z)*φ x) μ := by
    refine hT.integral_prod_left.congr (ae_of_all _ (fun x => integral_mul_const (φ x) _))
  have hig : Integrable (fun x => g x*φ x) μ :=
    by simpa only [mul_comm] using hg.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hB)
  rw [← integral_sub hi hig,← Real.norm_eq_abs]
  calc
    _ = ‖∫ x, D x*φ x ∂μ‖ := by
      congr 1
      apply integral_congr_ae (ae_of_all _ _)
      intro x
      simp only [← sub_mul,hDef]
    _ ≤ ∫ x, ‖D x*φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B*|D x| ∂μ := by
      have hDi : Integrable (fun x => D x*φ x) μ := by
        simpa only [mul_comm] using hD.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hB)
      apply integral_mono hDi.norm (hD.abs.const_mul B)
      intro x
      change ‖D x*φ x‖ ≤ B*|D x|
      rw [norm_mul,Real.norm_eq_abs (D x),mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
    _ = _ := integral_const_mul B _


end LSV
