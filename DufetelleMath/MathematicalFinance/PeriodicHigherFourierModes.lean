/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherConstantDiffusion
import DufetelleMath.MathematicalFinance.TangentHigherTerminalAdjoint
import Foundations.Analysis.ForcedFourierUniqueness

/-! Fourier coefficients of the periodic parabolic graph and its continuous trace. -/

open MeasureTheory Set intervalIntegral LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev zeroIndex (s : ℕ) : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩

/-- The order-zero value of a periodic Sobolev jet tested against a Fourier character. -/
def periodicHigherFourierCoefficient {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (i : Fin 2 → ℤ) : periodicSobolevHn Lx Ly s →L[ℝ] ℂ :=
  let C := Complex.ofRealCLM.compLpL 2 ((cellMeasure Lx).prod (cellMeasure Ly))
  let M := ((innerSL ℂ (rectangleFourierBasis hx hy i)).restrictScalars ℝ).comp C
  M.comp ((ContinuousLinearMap.proj (zeroIndex s)).comp (periodicSobolevHn Lx Ly s).subtypeL)

/-- Symbol of the undamped diffusion with horizontal drift. -/
def periodicDiffusionFourierRate (Lx Ly : ℝ) (κ β : ℝ) (i : Fin 2 → ℤ) : ℂ :=
  (κ : ℂ) * (rectangleDerivativeMultiplier Lx (i 0) ^ 2 + rectangleDerivativeMultiplier Ly (i 1) ^ 2) +
    (β : ℂ) * rectangleDerivativeMultiplier Lx (i 0)

private theorem coefficient_restrict {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {r s : ℕ} (h : r ≤ s)
    (i : Fin 2 → ℤ) (u : periodicSobolevHn Lx Ly s) :
    periodicHigherFourierCoefficient hx hy r i (periodicSobolevHnRestrict Lx Ly h u) =
      periodicHigherFourierCoefficient hx hy s i u := rfl

private theorem coefficient_dx {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (i : Fin 2 → ℤ) (u : periodicSobolevHn Lx Ly (s + 1)) :
    periodicHigherFourierCoefficient hx hy s i (periodicSobolevHnDx Lx Ly s u) =
      rectangleDerivativeMultiplier Lx (i 0) * periodicHigherFourierCoefficient hx hy (s + 1) i u := by
  have h := periodicSobolevHn_fourier_tests hx hy (s + 1) u (zeroIndex s).shiftX i
  change periodicHigherFourierCoefficient hx hy s i (periodicSobolevHnDx Lx Ly s u) =
    rectangleDerivativeMultiplier Lx (i 0) ^ (1 : ℕ) * (rectangleDerivativeMultiplier Ly (i 1) ^ (0 : ℕ) *
      periodicHigherFourierCoefficient hx hy (s + 1) i u) at h
  simpa only [pow_zero, pow_one, one_mul] using h

private theorem coefficient_dy {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (i : Fin 2 → ℤ) (u : periodicSobolevHn Lx Ly (s + 1)) :
    periodicHigherFourierCoefficient hx hy s i (periodicSobolevHnDy Lx Ly s u) =
      rectangleDerivativeMultiplier Ly (i 1) * periodicHigherFourierCoefficient hx hy (s + 1) i u := by
  have h := periodicSobolevHn_fourier_tests hx hy (s + 1) u (zeroIndex s).shiftY i
  change periodicHigherFourierCoefficient hx hy s i (periodicSobolevHnDy Lx Ly s u) =
    rectangleDerivativeMultiplier Lx (i 0) ^ (0 : ℕ) * (rectangleDerivativeMultiplier Ly (i 1) ^ (1 : ℕ) *
      periodicHigherFourierCoefficient hx hy (s + 1) i u) at h
  simpa only [pow_zero, pow_one, one_mul] using h

set_option maxHeartbeats 1300000 in
private theorem coefficient_spatial_diffusion {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (κ β : ℝ) (i : Fin 2 → ℤ) (u : periodicSobolevHn Lx Ly (s + 2)) :
    periodicHigherFourierCoefficient hx hy s i
      ((periodicHigherDampedDiffusionForm Lx Ly s κ β +
        periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) u) =
      periodicDiffusionFourierRate Lx Ly κ β i * periodicHigherFourierCoefficient hx hy (s + 2) i u := by
  simp only [periodicHigherDampedDiffusionForm, add_apply,
    sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sub_add_cancel, map_add, map_smul, coefficient_dx, coefficient_dy, coefficient_restrict,
    Complex.real_smul, periodicDiffusionFourierRate]
  ring

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Both Bochner coordinates of the constant periodic diffusion solve the
same zero-trace scalar mode equation, including the zero frequency. -/
theorem periodicHigherDiffusionOperator_fourier_modes {Lx Ly T : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T) (s : ℕ) (κ β : ℝ)
    (g : periodicHigherEnergyGraph Lx Ly T s) (i : Fin 2 → ℤ) :
    let μ := volume.restrict (Ioc 0 T)
    let F := periodicHigherDiffusionOperator Lx Ly T s κ β g
    let f (t : ℝ) := periodicHigherFourierCoefficient hx hy s i (F t)
    let r := periodicDiffusionFourierRate Lx Ly κ β i
    let u := Analysis.forcedFourierMode r f
    (∀ᵐ t ∂μ, periodicHigherFourierCoefficient hx hy (s + 2) i (g.val.1 t) = u t) ∧
      (∀ᵐ t ∂μ, periodicHigherFourierCoefficient hx hy s i (g.val.2 t) = r * u t + f t) := by
  intro μ F f r u
  let J := periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)
  let A := periodicHigherDampedDiffusionForm Lx Ly s κ β + J
  let C := periodicHigherFourierCoefficient hx hy s i
  let G := periodicHigherFourierCoefficient hx hy (s + 2) i
  let d (t : ℝ) := C (g.val.2 t)
  let _ : CompleteSpace (periodicSobolevHn Lx Ly s) := completeSpace_periodicSobolevHn Lx Ly s
  have iG : IntervalIntegrable (fun t => g.val.2 t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((Lp.memLp g.val.2).integrable (by norm_num))
  have ider : IntervalIntegrable d volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((C.comp_memLp' (Lp.memLp g.val.2)).integrable (by norm_num))
  have iforcing : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((C.comp_memLp' (Lp.memLp F)).integrable (by norm_num))
  have value : ∀ᵐ t ∂μ, G (g.val.1 t) = ∫ s in 0..t, d s := by
    have rel := (Analysis.mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.prop
    filter_upwards [rel, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht htI
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le htI.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right htI.2
    have hvol : (∫ s in 0..t, g.val.2 s ∂μ) = ∫ s in 0..t, g.val.2 s := by
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right htI.2)]
    calc
      _ = C (J (g.val.1 t)) := rfl
      _ = C (∫ s in 0..t, g.val.2 s) := congrArg C (ht.trans hvol)
      _ = _ := (C.intervalIntegral_comp_comm (iG.mono_set hsub)).symm
  have source : ∀ᵐ t ∂μ, F t = (-A) (g.val.1 t) + g.val.2 t := by
    have H := Analysis.timeEnergyOperatorPath_coe J 0 (BoundedContinuousFunction.const ℝ (-A)) g
    rw [Analysis.timeEnergyOperatorPath_const] at H
    exact H
  have eq : ∀ᵐ t ∂μ, d t = r * (∫ s in 0..t, d s) + f t := by
    filter_upwards [source,value] with t hF hG
    have mode : C (A (g.val.1 t)) = r * G (g.val.1 t) :=
      coefficient_spatial_diffusion hx hy s κ β i (g.val.1 t)
    have hf : f t = -(r * G (g.val.1 t)) + d t := calc
      f t = C ((-A) (g.val.1 t) + g.val.2 t) := congrArg C hF
      _ = C ((-A) (g.val.1 t)) + C (g.val.2 t) := C.map_add _ _
      _ = -(C (A (g.val.1 t))) + d t := congrArg (· + d t) (C.map_neg (A (g.val.1 t)))
      _ = _ := congrArg (fun w : ℂ => -w + d t) mode
    calc
      d t = r * G (g.val.1 t) + (-(r * G (g.val.1 t)) + d t) := (add_neg_cancel_left _ _).symm
      _ = r * G (g.val.1 t) + f t := congrArg (r * G (g.val.1 t) + ·) hf.symm
      _ = _ := congrArg (fun w => r * w + f t) hG
  obtain ⟨hm,hd⟩ := Analysis.forcedFourierMode_eq_of_ae_primitive r f d hT iforcing ider eq
  refine ⟨?_,hd⟩
  filter_upwards [value, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t hval ht
  exact hval.trans (hm (Ioc_subset_Icc_self ht))

set_option maxHeartbeats 1300000 in
/-- The continuous Sobolev trace has the Duhamel coefficient at every
observation time, so the spectral trace estimate applies at either endpoint. -/
theorem periodicHigherDiffusionOperator_fourier_trace {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (κ β : ℝ) (g : periodicHigherEnergyGraph 1 1 T s) (i : Fin 2 → ℤ)
    (t : ↥(Icc 0 T)) :
    let F := periodicHigherDiffusionOperator 1 1 T s κ β g
    let f (t : ℝ) := periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (F t)
    let r := periodicDiffusionFourierRate 1 1 κ β i
    periodicHigherFourierCoefficient zero_lt_one zero_lt_one (s + 1) i
      (periodicHigherContinuousTrace hT s g t) = Analysis.forcedFourierMode r f t.val := by
  intro F f r
  let C := periodicHigherFourierCoefficient zero_lt_one zero_lt_one (s + 1) i
  let B := periodicHigherContinuousTrace hT s g
  let v (t : ℝ) := C (B (Analysis.clampTimeInterval hT t))
  let u := Analysis.forcedFourierMode r f
  have hB := periodicHigherContinuousTrace_spec hT s g
  have hF : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (((periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i).comp_memLp' (Lp.memLp F)).integrable (by norm_num))
  have cv : Continuous v := C.continuous.comp (B.continuous.comp (Analysis.clampTimeInterval hT).continuous)
  have cu := (Analysis.forcedFourierMode_evolution r f hT hF).2.1
  have ev : v =ᵐ[volume.restrict (Ioc 0 T)] u := by
    filter_upwards [hB.2, (periodicHigherDiffusionOperator_fourier_modes zero_lt_one zero_lt_one hT s κ β g i).1] with q hq hmode
    change C (B (Analysis.clampTimeInterval hT q)) = u q
    rw [hq, coefficient_restrict]
    exact hmode
  have eq : EqOn v u (Icc 0 T) := by
    by_cases h : T = 0
    · intro q hq
      have z : q = 0 := le_antisymm (h ▸ hq.2) hq.1
      have ht0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
      rw [z]
      change C (B (Analysis.clampTimeInterval hT 0)) = u 0
      rw [Analysis.clampTimeInterval_apply_of_mem hT ht0, hB.1, map_zero]
      exact (Analysis.forcedFourierMode_evolution r f hT hF).1.symm
    · have hI : v =ᵐ[volume.restrict (Ioo 0 T)] u := by
        rwa [restrict_Ioo_eq_restrict_Ioc]
      have eqI := Measure.eqOn_Ioo_of_ae_eq volume hI cv.continuousOn (cu.mono Ioo_subset_Icc_self)
      exact eqI.of_subset_closure cv.continuousOn cu Ioo_subset_Icc_self (by rw [closure_Ioo (Ne.symm h)])
  have H := eq t.prop
  change C (B (Analysis.clampTimeInterval hT t.val)) = u t.val at H
  rw [Analysis.clampTimeInterval_apply_of_mem hT t.prop] at H
  exact H

end
end DufetelleMath.MathematicalFinance
