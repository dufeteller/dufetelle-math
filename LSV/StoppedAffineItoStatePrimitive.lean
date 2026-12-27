/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.AffineItoStatePrimitive
import LSV.ScalarPathGeneratorAction
import LSV.LocalizedItoStoppingIdentity

/-! Drift and noise of a deterministically time-varying affine test at a stop. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace LSV

/-- Evaluate the affine test on the stopped clock as well as the stopped
state. The primitive uses the drift before the stop and vanishes after it. -/
theorem stoppedAffineItoState_eq_primitive
    {T : ℝ} (hT : 0 ≤ T)
    (Y M N : C(Icc (0 : ℝ) T,ℝ)) (b A A' c c' : ℝ → ℝ)
    (σ : Icc (0 : ℝ) T)
    (hcc : ContinuousOn c (Icc 0 T)) (hAc : ContinuousOn A' (Icc 0 T))
    (hCc : ContinuousOn c' (Icc 0 T))
    (hA : ∀ r ∈ Icc 0 T, HasDerivAt A (A' r) r) (hc : ∀ r ∈ Icc 0 T, HasDerivAt c (c' r) r)
    (hb : IntegrableOn b (Ioc 0 T)) (hM₀ : M ⟨0,le_rfl,hT⟩ = 0)
    (hY : ∀ r, Y r = Y ⟨0,le_rfl,hT⟩+M r+∫ s in Ioc 0 r.val,b s)
    (hN : ∀ r, c r.val*M r = N r+∫ s in Ioc 0 r.val,M (scalarTimeClamp T hT s)*c' s)
    (hFrozen : ∀ r, σ ≤ r → N r = N σ) (q : ℝ → ℝ)
    (hQ : ∀ᵐ r ∂volume.restrict (Ioc 0 T),
      (r ≤ σ.val → A' r+c' r*Y (scalarTimeClamp T hT r)+c r*b r = -(q r)/2) ∧
      (σ.val < r → q r = 0))
    (t : Icc (0 : ℝ) T) :
    let r := min t σ
    A r.val+c r.val*Y r = A 0+c 0*Y ⟨0,le_rfl,hT⟩+N t+
      ∫ s in Ioc 0 t.val,-(q s)/2 := by
  intro r
  let cl := scalarTimeClamp T hT
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hCl (x : ℝ) (hx : x ∈ Icc 0 T) : (cl x).val = x := by
    change max 0 (min T x) = x
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have hClr : cl r.val = r := Subtype.ext (hCl _ r.2)
  have hCl₀ : cl 0 = t₀ := Subtype.ext (hCl _ t₀.2)
  let Z (x : ℝ) := Y (cl x)
  let P (x : ℝ) := M (cl x)
  let Q (x : ℝ) := N (cl x)
  have hb' : IntervalIntegrable b volume 0 T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hb
  have hZ (x : ℝ) (hx : x ∈ Icc 0 T) : Z x = Z 0+P x+∫ s in (0 : ℝ)..x,b s := by
    simpa only [Z,P,hCl₀,hCl x hx,intervalIntegral.integral_of_le hx.1] using hY (cl x)
  have hPr : c r.val*P r.val = Q r.val+∫ s in (0 : ℝ)..r.val,P s*c' s := by
    simpa only [P,Q,hClr,cl,intervalIntegral.integral_of_le r.2.1] using hN r
  have hh := affineItoState_eq_primitive Z P Q b A A' c c' hT r.2
    (Y.continuous.comp cl.continuous) (M.continuous.comp cl.continuous) hcc hAc hCc hA hc
    hb' (by simpa only [P,hCl₀] using hM₀) hZ hPr
  have hEq : N r = N t := by
    by_cases h : t ≤ σ
    · simp [r,min_eq_left h]
    · have h' := le_of_lt (lt_of_not_ge h)
      simpa only [r,min_eq_right h'] using (hFrozen t h').symm
  have hBefore : (∫ s in Ioc 0 r.val,A' s+c' s*Z s+c s*b s) = ∫ s in Ioc 0 r.val,-(q s)/2 := by
    apply integral_congr_ae
    have hsub : Ioc (0 : ℝ) r.val ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl r.2.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hQ,ae_restrict_mem measurableSet_Ioc] with s h hs
    exact h.1 (hs.2.trans (min_le_right t σ))
  have hAfter : (∫ s in Ioc 0 t.val,-(q s)/2) = ∫ s in Ioc 0 r.val,-(q s)/2 := by
    have hsub : Ioc (0 : ℝ) t.val ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl t.2.2
    calc
      _ = ∫ s in Ioc 0 t.val,(Iic σ.val).indicator (fun s : ℝ => -(q s)/2) s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hQ] with s h
        by_cases hs : s ≤ σ.val
        · exact (indicator_of_mem (show s ∈ Iic σ.val from hs) (fun x : ℝ => -(q x)/2)).symm
        · rw [indicator_of_notMem (show s ∉ Iic σ.val from hs),h.2 (lt_of_not_ge hs),neg_zero,zero_div]
      _ = _ := by
        have hSet : Ioc (0 : ℝ) t.val ∩ Iic σ.val = Ioc 0 r.val := by
          ext s
          change ((0 < s ∧ s ≤ t.val) ∧ s ≤ σ.val) ↔ (0 < s ∧ s ≤ min t.val σ.val)
          rw [le_min_iff]
          tauto
        rw [setIntegral_indicator measurableSet_Iic,hSet]
  rw [intervalIntegral.integral_of_le r.2.1,hBefore,← hAfter] at hh
  simpa only [Z,Q,hClr,hCl₀,hEq] using hh

end LSV
