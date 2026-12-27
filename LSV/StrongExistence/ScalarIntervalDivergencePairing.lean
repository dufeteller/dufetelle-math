/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarAbsorbingCumulative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Pairing a weak divergence equation with a spatial primitive. -/

open MeasureTheory Set Filter
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Fubini for the two opposite primitives on a compact interval. -/
theorem integral_mul_rightPrimitive_eq_leftPrimitive_mul {l r : ℝ} (hlr : l ≤ r)
    (u w : ℝ → ℝ) (hu : IntegrableOn u (Ioc l r)) (hw : IntegrableOn w (Ioc l r)) :
    (∫ x in Ioc l r,u x*(∫ y in x..r,w y)) =
      ∫ y in Ioc l r,(∫ x in l..y,u x)*w y := by
  let m := (volume : Measure ℝ).restrict (Ioc l r)
  let V := {z : ℝ × ℝ | z.1 < z.2}
  let f := V.indicator (fun z : ℝ × ℝ => u z.1*w z.2)
  have hV : MeasurableSet V := measurableSet_lt measurable_fst measurable_snd
  have hi : Integrable f (m.prod m) := (hu.mul_prod hw).indicator hV
  have hl (x : ℝ) (hx : x ∈ Ioc l r) :
      u x*(∫ y in x..r,w y) = ∫ y,f (x,y) ∂m := by
    have he : (fun y => f (x,y)) = (Ioi x).indicator (fun y => u x*w y) := rfl
    have hset : Ioc l r ∩ Ioi x = Ioc x r := by
      ext z
      exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,fun hz => ⟨⟨hx.1.trans hz.1,hz.2⟩,hz.1⟩⟩
    rw [he, show (∫ y,(Ioi x).indicator (fun y => u x*w y) y ∂m) =
        ∫ y in Ioc l r,(Ioi x).indicator (fun y => u x*w y) y from rfl,
      setIntegral_indicator measurableSet_Ioi,hset,intervalIntegral.integral_of_le hx.2,integral_const_mul]
  have hr (y : ℝ) (hy : y ∈ Ioc l r) :
      (∫ x,f (x,y) ∂m) = (∫ x in l..y,u x)*w y := by
    have he : (fun x => f (x,y)) = (Iio y).indicator (fun x => u x*w y) := rfl
    have hset : Ioc l r ∩ Iio y = Ioo l y := by
      ext z
      exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,hz.2.le.trans hy.2⟩,hz.2⟩⟩
    rw [he, show (∫ x,(Iio y).indicator (fun x => u x*w y) x ∂m) =
        ∫ x in Ioc l r,(Iio y).indicator (fun x => u x*w y) x from rfl,
      setIntegral_indicator measurableSet_Iio,hset,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le hy.1.le,integral_mul_const]
  calc
    _ = ∫ x,(∫ y,f (x,y) ∂m) ∂m := integral_congr_ae
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono hl)
    _ = ∫ y,(∫ x,f (x,y) ∂m) ∂m := integral_integral_swap hi
    _ = _ := integral_congr_ae ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono hr)

/-- Testing the divergence identity on the closed interval identifies
the flux as the primitive of the time increment. -/
theorem scalar_interval_divergence_flux_eq_primitive
    {l r : ℝ} (hlr : l ≤ r) (U V : ℝ → ℝ)
    (hU : IntegrableOn U (Ioc l r)) (hV : IntegrableOn V (Ioc l r))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in Ioc l r,U x*φ x) + (∫ x in Ioc l r,V x*deriv φ x) = 0) :
    (∫ x in Ioc l r,U x) = 0 ∧
      V =ᵐ[volume.restrict (Ioc l r)] (fun x => ∫ y in l..x,U y) := by
  let m := (volume : Measure ℝ).restrict (Ioc l r)
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := l) (b := r))
  let R := |l|+|r|+1
  let θ : ContDiffBump (0 : ℝ) :=
    { rIn := R, rOut := R+1, rIn_pos := by dsimp [R]; positivity, rIn_lt_rOut := by linarith }
  have hθ (x : ℝ) (hx : x ∈ Icc l r) : θ x = 1 ∧ deriv (θ : ℝ → ℝ) x = 0 := by
    have h₁ := (neg_abs_le l).trans hx.1
    have h₂ := hx.2.trans (le_abs_self r)
    have hxR : x ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero]
      exact (abs_le.mpr ⟨by linarith only [h₁,abs_nonneg r],by linarith only [h₂,abs_nonneg l]⟩ :
        |x| ≤ |l|+|r|).trans_lt (by dsimp [R]; linarith)
    have hη := θ.eventuallyEq_one_of_mem_ball hxR
    exact ⟨hη.eq_of_nhds,hη.deriv_eq.trans (deriv_const _ _)⟩
  have hMass := h θ θ.contDiff θ.hasCompactSupport
  have h₁ : (fun x => U x*θ x) =ᵐ[m] U := hmem.mono (fun x hx => by
    dsimp only
    rw [(hθ x (Ioc_subset_Icc_self hx)).1,mul_one])
  have h₂ : (fun x => V x*deriv (θ : ℝ → ℝ) x) =ᵐ[m] fun _ => 0 :=
    hmem.mono (fun x hx => by dsimp only; rw [(hθ x (Ioc_subset_Icc_self hx)).2,mul_zero])
  rw [integral_congr_ae h₁,integral_congr_ae h₂,integral_zero,add_zero] at hMass
  refine ⟨hMass,?_⟩
  let P := fun x => ∫ y in l..x,U y
  have hU' : IntervalIntegrable U volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr hU
  have hP : ContinuousOn P (Icc l r) := by
    simpa only [P,uIcc_of_le hlr] using intervalIntegral.continuousOn_primitive_interval' hU'
      (a := l) left_mem_uIcc
  have hPi : Integrable P m := (hP.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  apply ae_eq_of_integral_contDiff_smul_eq hV.locallyIntegrable hPi.locallyIntegrable
  intro ψ hψ hψc
  obtain ⟨φ,hφ,hφc,hφr⟩ := exists_compact_rightPrimitive_test l r ψ hψ
  have h' := h φ hφ hφc
  have hUφ : (fun x => U x*φ x) =ᵐ[m] fun x => U x*(∫ y in x..r,ψ y) :=
    hmem.mono (fun x hx => by dsimp only; rw [(hφr x (Ioc_subset_Icc_self hx)).1])
  have hVφ : (fun x => V x*deriv φ x) =ᵐ[m] fun x => -(V x*ψ x) :=
    hmem.mono (fun x hx => by dsimp only; rw [(hφr x (Ioc_subset_Icc_self hx)).2.1,mul_neg])
  rw [integral_congr_ae hUφ,integral_congr_ae hVφ,integral_neg,
    integral_mul_rightPrimitive_eq_leftPrimitive_mul hlr U ψ hU
      (hψ.continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at h'
  change (∫ x, ψ x*V x ∂m) = ∫ x, ψ x*P x ∂m
  simp_rw [mul_comm (ψ _)]
  linarith only [h']

/-- Extend the weak pairing to a constant plus an integrable primitive. -/
theorem scalar_interval_divergence_pair_rightPrimitive
    {l r : ℝ} (hlr : l ≤ r) (U V H : ℝ → ℝ) (C : ℝ)
    (hU : IntegrableOn U (Ioc l r)) (hV : IntegrableOn V (Ioc l r))
    (hH : IntegrableOn H (Ioc l r))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x in Ioc l r,U x*φ x) + (∫ x in Ioc l r,V x*deriv φ x) = 0) :
    (∫ x in Ioc l r,U x*(C+∫ y in x..r,H y)) = ∫ x in Ioc l r,V x*H x := by
  obtain ⟨hMass,hP⟩ := scalar_interval_divergence_flux_eq_primitive hlr U V hU hV h
  have hH' : IntegrableOn H (uIcc l r) := by
    rw [uIcc_of_le hlr]
    exact hH.congr_set_ae Ioc_ae_eq_Icc.symm
  have hP' : ContinuousOn (fun x => ∫ y in x..r,H y) (Icc l r) := by
    simpa only [uIcc_of_le hlr] using intervalIntegral.continuousOn_primitive_interval_left hH'
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hP').isBounded.exists_norm_le
  have hPm : AEStronglyMeasurable (fun x => ∫ y in x..r,H y) (volume.restrict (Ioc l r)) :=
    (hP'.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hUP : IntegrableOn (fun x => U x*(∫ y in x..r,H y)) (Ioc l r) :=
    hU.mul_bdd hPm ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun x hx => hB _ ⟨x,Ioc_subset_Icc_self hx,rfl⟩))
  simp_rw [mul_add]
  rw [integral_add (hU.mul_const C) hUP,integral_mul_const,hMass,zero_mul,zero_add,
    integral_mul_rightPrimitive_eq_leftPrimitive_mul hlr U H hU hH]
  exact integral_congr_ae (hP.symm.mono (fun x hx => congrArg (fun z => z*H x) hx))

end LSV
