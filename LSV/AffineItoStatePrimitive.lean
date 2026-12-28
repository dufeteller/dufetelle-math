/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarIntegralProductRule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Combining the deterministic affine product with its Itô noise correction. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LSV

/-- The state `A+cY` has noise primitive `N` and the drift obtained by
ordinary product differentiation, assuming the actual weighted-noise
product identity for `N`. The state drift may be only time integrable. -/
theorem affineItoState_eq_primitive
    (Y M N b A A' c c' : ℝ → ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hYc : Continuous Y) (hMc : Continuous M) (hcc : ContinuousOn c (Icc 0 T))
    (hAc : ContinuousOn A' (Icc 0 T)) (hCc : ContinuousOn c' (Icc 0 T))
    (hA : ∀ r ∈ Icc 0 T, HasDerivAt A (A' r) r) (hc : ∀ r ∈ Icc 0 T, HasDerivAt c (c' r) r)
    (hb : IntervalIntegrable b volume 0 T) (hM₀ : M 0 = 0)
    (hY : ∀ r ∈ Icc 0 T, Y r = Y 0+M r+∫ s in 0..r,b s)
    (hN : c t*M t = N t+∫ s in 0..t,M s*c' s) :
    A t+c t*Y t = A 0+c 0*Y 0+N t+
      ∫ s in 0..t,A' s+c' s*Y s+c s*b s := by
  let Z (r : ℝ) := Y r-M r
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsubU : uIcc (0 : ℝ) t ⊆ Icc 0 T := by simpa only [uIcc_of_le ht.1] using hsub
  have hb' : IntervalIntegrable b volume 0 t := hb.mono_set (by simpa only [uIcc_of_le hT] using hsubU)
  have hZ (r : ℝ) (hr : r ∈ Icc 0 t) : Z r = Z 0+∫ s in 0..r,b s := by
    change Y r-M r = (Y 0-M 0)+_
    rw [hY r (hsub hr),hM₀,sub_zero]
    ring
  have hCcI : IntervalIntegrable c' volume 0 t := (hCc.mono hsubU).intervalIntegrable
  have hAi : IntervalIntegrable A' volume 0 t := (hAc.mono hsubU).intervalIntegrable
  have hDiffA : (∫ s in 0..t,A' s) = A t-A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hA r (hsubU hr)) hAi
  have hC (r : ℝ) (hr : r ∈ Icc 0 t) : c r = c 0+∫ s in 0..r,c' s := by
    have hrSub : uIcc (0 : ℝ) r ⊆ Icc 0 T := by
      rw [uIcc_of_le hr.1]
      exact Icc_subset_Icc le_rfl (hr.2.trans ht.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hc s (hrSub hs)) (hCc.mono hrSub).intervalIntegrable]
    ring
  have hP := scalar_integrated_product_identity Z c b c' t ht.1 hb' hCcI hZ hC
  have hPc : Continuous Z := hYc.sub hMc
  have hProductI : IntervalIntegrable (fun s => b s*c s+Z s*c' s) volume 0 t :=
    (hb'.mul_continuousOn (hcc.mono hsubU)).add ((hPc.continuousOn.mul (hCc.mono hsubU)).intervalIntegrable)
  have hNoiseI : IntervalIntegrable (fun s => M s*c' s) volume 0 t :=
    (hMc.continuousOn.mul (hCc.mono hsubU)).intervalIntegrable
  have hEq : (∫ s in 0..t,A' s+c' s*Y s+c s*b s) =
      (∫ s in 0..t,A' s)+(∫ s in 0..t,b s*c s+Z s*c' s)+(∫ s in 0..t,M s*c' s) := by
    calc
      _ = ∫ s in 0..t,(A' s+(b s*c s+Z s*c' s))+M s*c' s := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [Z]
        ring
      _ = (∫ s in 0..t,A' s+(b s*c s+Z s*c' s))+(∫ s in 0..t,M s*c' s) :=
        intervalIntegral.integral_add (hAi.add hProductI) hNoiseI
      _ = _ := congrArg (fun x : ℝ => x+(∫ s in 0..t,M s*c' s)) (intervalIntegral.integral_add hAi hProductI)
  rw [hEq,hDiffA,← hP]
  have hInit : Z 0 = Y 0 := by dsimp only [Z]; rw [hM₀,sub_zero]
  rw [hInit]
  calc
    A t+c t*Y t = A t+((Y t-M t)*c t+c t*M t) := by ring
    _ = _ := by
      rw [hN]
      dsimp only [Z]
      ring

end LSV
