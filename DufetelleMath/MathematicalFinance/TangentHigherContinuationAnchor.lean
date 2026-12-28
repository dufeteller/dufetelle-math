/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherConstantDiffusion
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyEmbedding
import DufetelleMath.MathematicalFinance.TangentReferenceInterpolation

/-! Identification and invertibility of the higher physical continuation anchor. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

section TimeForms

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Changing the spatial form on a null set has no effect on the parabolic
operator in the Bochner space. -/
private theorem anchorTimeOperatorPath_congr_ae (J : H →L[ℝ] V) (a : ℝ)
    (A B : BoundedContinuousFunction ℝ (H →L[ℝ] V)) (h : A =ᵐ[μ] B) :
    Analysis.timeEnergyOperatorPath (μ := μ) J a A = Analysis.timeEnergyOperatorPath (μ := μ) J a B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [h, Analysis.timeEnergyOperatorPath_coe J a A u, Analysis.timeEnergyOperatorPath_coe J a B u]
    with t ht hu hv
  change (Analysis.timeEnergyOperatorPath (μ := μ) J a A u) t = (Analysis.timeEnergyOperatorPath (μ := μ) J a B u) t
  rw [hu, hv, ht]

end TimeForms

private abbrev HigherSmooth := smoothPeriodicFunctions 1 1

private def anchorSmoothDx (u : HigherSmooth) : HigherSmooth :=
  ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩

private def anchorSmoothDy (u : HigherSmooth) : HigherSmooth :=
  ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩

/-- The higher constant reference has the same smooth action as the negative
divergence of the two physical reference currents. -/
theorem periodicHigherContinuationAnchorForm_on_smooth (s : ℕ) (u : HigherSmooth) :
    ∃ v : HigherSmooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent tangentContinuationAnchorData u.val) z +
        partialY (tangentFactorCurrent tangentContinuationAnchorData u.val) z)) ∧
      (-(periodicHigherDampedDiffusionForm 1 1 s (1 / 2) (1 / 2) +
        periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)))
          (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v := by
  let dx := anchorSmoothDx u
  let dy := anchorSmoothDy u
  let xx := anchorSmoothDx dx
  let yy := anchorSmoothDy dy
  let v : HigherSmooth := -((1 / 2 : ℝ) • (xx + yy) + (1 / 2 : ℝ) • dx)
  refine ⟨v, ?_, ?_⟩
  · rw [tangentPriceCurrent_continuationAnchor, tangentFactorCurrent_continuationAnchor]
    have x : (fun z => (partialX u.val z + u.val z) / 2) =
        fun z => (1 / 2 : ℝ) * (partialX u.val z + u.val z) := funext fun _ => by ring
    have y : (fun z => partialY u.val z / 2) = fun z => (1 / 2 : ℝ) * partialY u.val z :=
      funext fun _ => by ring
    rw [x,y,partialX_test_const_mul _ _ ((smooth_partialX _ u.prop.1).add u.prop.1),
      partialX_test_add _ _ (smooth_partialX _ u.prop.1) u.prop.1,
      partialY_test_const_mul _ _ (smooth_partialY _ u.prop.1)]
    funext z
    change -((1 / 2 : ℝ) * (partialX (partialX u.val) z + partialY (partialY u.val) z) +
      (1 / 2 : ℝ) * partialX u.val z) = _
    ring
  · let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
    let Dx := periodicSobolevHnDx 1 1 s
    let Dy := periodicSobolevHnDy 1 1 s
    let Dx' := periodicSobolevHnDx 1 1 (s + 1)
    let Dy' := periodicSobolevHnDy 1 1 (s + 1)
    let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
    let w := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u
    let j := smoothPeriodicHigherSobolevLinearMap 1 1 s
    change -(((1 / 2 : ℝ) • (Dx (Dx' w) + Dy (Dy' w)) +
      (1 / 2 : ℝ) • Dx (R w)) - J w + J w) = j v
    rw [sub_add_cancel]
    simp only [v, xx, yy, dx, dy, anchorSmoothDx, anchorSmoothDy, Dx, Dy, Dx', Dy', R, w, j,
      periodicSobolevHnDx_on_smooth, periodicSobolevHnDy_on_smooth, periodicSobolevHnRestrict_on_smooth,
      map_smul, map_add, map_neg]

private abbrev AnchorHigherForm (s : ℕ) :=
  periodicSobolevHn 1 1 (s + 2) →L[ℝ] periodicSobolevHn 1 1 s

local instance (s : ℕ) : NormedAddCommGroup (AnchorHigherForm s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevHn 1 1 (s + 2))
    (periodicSobolevHn 1 1 s) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Identifying a path with the physical reference on smooth fields on the
time interval identifies the full zero-trace operator with the undamped
constant periodic diffusion and drift. -/
theorem periodicHigherContinuationAnchorPath_eq {T : ℝ} (s : ℕ)
    (B : BoundedContinuousFunction ℝ (AnchorHigherForm s))
    (hB : ∀ t ∈ Icc 0 T, ∀ u : HigherSmooth, ∃ v : HigherSmooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent tangentContinuationAnchorData u.val) z +
        partialY (tangentFactorCurrent tangentContinuationAnchorData u.val) z)) ∧
      B t (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v) :
    periodicHigherTimeOperatorPath 1 1 T s B = periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2) := by
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let A := -(periodicHigherDampedDiffusionForm 1 1 s (1 / 2) (1 / 2) + J)
  let C := BoundedContinuousFunction.const ℝ A
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : B t = A := by
    apply ContinuousLinearMap.ext
    intro w
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)).induction_on w
      (isClosed_eq (B t).continuous A.continuous) fun u => ?_
    obtain ⟨v,hv,eqv⟩ := hB t ht u
    obtain ⟨w,hw,eqw⟩ := periodicHigherContinuationAnchorForm_on_smooth s u
    have e : v = w := Subtype.ext (hv.trans hw.symm)
    exact (eqv.trans (congrArg (smoothPeriodicHigherSobolevLinearMap 1 1 s) e)).trans eqw.symm
  have hBC : B =ᵐ[μ] C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
    exact he t (Ioc_subset_Icc_self ht)
  exact (anchorTimeOperatorPath_congr_ae (μ := μ) J 0 B C hBC).trans
    (Analysis.timeEnergyOperatorPath_const (μ := μ) J 0 A)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Surjectivity from Fourier evolution and injectivity from the energy
graph give the bounded inverse at the constant higher reference. -/
theorem periodicHigherContinuationAnchorPath_isInvertible {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (B : BoundedContinuousFunction ℝ (AnchorHigherForm s))
    (hB : ∀ t ∈ Icc 0 T, ∀ u : HigherSmooth, ∃ v : HigherSmooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent tangentContinuationAnchorData u.val) z +
        partialY (tangentFactorCurrent tangentContinuationAnchorData u.val) z)) ∧
      B t (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v)
    (hi : Function.Injective (periodicHigherTimeOperatorPath 1 1 T s B)) :
    (periodicHigherTimeOperatorPath 1 1 T s B).IsInvertible := by
  let _ := completeSpace_periodicHigherEnergyGraph 1 1 T s
  let _ := completeSpace_periodicSobolevHn 1 1 s
  let F := periodicHigherTimeOperatorPath 1 1 T s B
  have he : F = periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2) :=
    periodicHigherContinuationAnchorPath_eq s B hB
  have hs : Function.Surjective F := by
    intro f
    obtain ⟨u, hu⟩ := exists_periodicHigherDiffusionOperator_preimage
      zero_lt_one zero_lt_one hT s (1 / 2) (1 / 2) (by norm_num) f
    exact ⟨u, (DFunLike.congr_fun he u).trans hu⟩
  exact Analysis.isInvertible_of_bijective F ⟨hi,hs⟩


/-- At parameter zero, the higher physical interpolation has the
constant periodic inverse once injectivity has been transferred from
the energy graph. -/
theorem interpolatedTangentHigherAnchor_isInvertible {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (B : BoundedContinuousFunction ℝ (AnchorHigherForm s))
    (hB : ∀ t (ht : t ∈ Icc 0 T), ∀ u : HigherSmooth, ∃ v : HigherSmooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent
          (interpolateTangentReference ⟨0,left_mem_Icc.mpr zero_le_one⟩ (d ⟨t,ht⟩)) u.val) z +
        partialY (tangentFactorCurrent
          (interpolateTangentReference ⟨0,left_mem_Icc.mpr zero_le_one⟩ (d ⟨t,ht⟩)) u.val) z)) ∧
      B t (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v)
    (hi : Function.Injective (periodicHigherTimeOperatorPath 1 1 T s B)) :
    (periodicHigherTimeOperatorPath 1 1 T s B).IsInvertible := by
  apply periodicHigherContinuationAnchorPath_isInvertible hT s B _ hi
  intro t ht u
  simpa only [interpolateTangentReference_zero (d ⟨t,ht⟩) (hx ⟨t,ht⟩) (hy ⟨t,ht⟩)] using hB t ht u

end
end DufetelleMath.MathematicalFinance
