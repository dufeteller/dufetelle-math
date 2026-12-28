/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiLinearVariation

/-! Integrated errors for linearized weights and variance-clock heights. -/

open Set MeasureTheory
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The pathwise quadratic remainder also includes the integrated error
between the true weight increment and its first-order approximation. -/
theorem abs_dissipativeLamperti_firstVariation_error_with_linearized_weight_le
    {a a' X Z J I c w b P : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hX : Continuous X) (hZ : Continuous Z) (hc : Continuous c) (hw : Continuous w)
    (hb : Continuous b) (hP : Continuous P) (hc₀ : ∀ s, 0 ≤ c s)
    {L K B δ t : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B) (hPath : ∀ s ∈ Icc 0 t, |Z s-X s| ≤ δ)
    (hEqX : ∀ s ∈ Icc 0 t, X s = J s-∫ r in (0 : ℝ)..s, c r*a (X r))
    (hEqZ : ∀ s ∈ Icc 0 t, Z s = I s-∫ r in (0 : ℝ)..s, w r*a (Z r))
    (hEqP : ∀ s ∈ Icc 0 t, P s = I s-J s-∫ r in (0 : ℝ)..s,
      c r*a' (X r)*P r+b r*a (X r)) :
    |Z t-X t-P t| ≤ 2*((K*δ^2/2)*(∫ r in (0 : ℝ)..t,c r)+
      (L*δ)*(∫ r in (0 : ℝ)..t,|w r-c r|)+B*(∫ r in (0 : ℝ)..t,|w r-c r-b r|)) := by
  let xc : C(Icc (0 : ℝ) t, ℝ) := ⟨X ∘ Subtype.val,hX.comp continuous_subtype_val⟩
  let cc : C(Icc (0 : ℝ) t, ℝ) := ⟨c ∘ Subtype.val,hc.comp continuous_subtype_val⟩
  let e := fun r => w r-c r-b r
  have he : Continuous e := (hw.sub hc).sub hb
  let ec : C(Icc (0 : ℝ) t, ℝ) := ⟨e ∘ Subtype.val,he.comp continuous_subtype_val⟩
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun s => (hDa s).continuousAt)
  obtain ⟨D,hD,_⟩ := exists_dissipativeLamperti_linearVariation ht xc cc ha hCa' hSign
    (fun s => hc₀ s.val) hB hBound
  let Q := fun r => D (0,ec) (projIcc 0 t ht r)
  have hQ : Continuous Q := (D (0,ec)).continuous.comp continuous_projIcc
  have hEqQ (s : ℝ) (hs : s ∈ Icc 0 t) :
      Q s = -(∫ r in (0 : ℝ)..s, c r*a' (X r)*Q r+e r*a (X r)) := by
    have h := hD (0,ec) ⟨s,hs⟩
    rw [ContinuousMap.zero_apply,zero_sub] at h
    change D (0,ec) ⟨s,hs⟩ = -(∫ r in (0 : ℝ)..s,
      c (projIcc 0 t ht r)*a' (X (projIcc 0 t ht r))*Q r+e (projIcc 0 t ht r)*a (X (projIcc 0 t ht r))) at h
    have hQs : Q s = D (0,ec) ⟨s,hs⟩ := by
      change D (0,ec) (projIcc 0 t ht s) = _
      rw [projIcc_of_mem ht hs]
    rw [hQs,h]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    dsimp only
    rw [projIcc_of_mem ht ⟨hr.1,hr.2.trans hs.2⟩]
  let A := fun r => c r*a' (X r)
  let F := fun r => e r*a (X r)
  let JQ := fun s => -(∫ r in (0 : ℝ)..s,F r)
  have hA : Continuous A := hc.mul (hCa'.comp hX)
  have hF : Continuous F := he.mul (ha.comp hX)
  have hJQ : Continuous JQ :=
    (intervalIntegral.continuous_primitive (fun s r => hF.intervalIntegrable s r) 0).neg
  have hSource (s : ℝ) (hs : s ∈ Icc 0 t) : Q s = JQ s-∫ r in (0 : ℝ)..s,A r*Q r := by
    rw [hEqQ s hs]
    change -(∫ r in (0 : ℝ)..s,A r*Q r+F r) = JQ s-∫ r in (0 : ℝ)..s,A r*Q r
    have hAQ : IntervalIntegrable (fun r => A r*Q r) volume 0 s := (hA.mul hQ).intervalIntegrable 0 s
    rw [intervalIntegral.integral_add hAQ (hF.intervalIntegrable 0 s)]
    dsimp only [JQ]
    ring
  have hJQBound (s : ℝ) (hs : s ∈ Icc 0 t) : |JQ s| ≤ B*(∫ r in (0 : ℝ)..t,|e r|) := by
    dsimp only [JQ]
    rw [abs_neg,← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ r in (0 : ℝ)..s,|F r| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ r in (0 : ℝ)..s,B*|e r| := intervalIntegral.integral_mono_on hs.1
        (hF.abs.intervalIntegrable 0 s) ((continuous_const.mul he.abs).intervalIntegrable 0 s)
        (fun r _ => by dsimp only [F]; rw [abs_mul,mul_comm B]; exact mul_le_mul_of_nonneg_left (hBound _) (abs_nonneg _))
      _ ≤ _ := by
        have hCont := continuous_const (y := B) |>.mul he.abs
        have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hCont.intervalIntegrable 0 s) (hCont.intervalIntegrable s t)
        change (∫ r in (0 : ℝ)..s,B*|e r|)+(∫ r in s..t,B*|e r|) =
          ∫ r in (0 : ℝ)..t,B*|e r| at hAdd
        have hPos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hs.2
          (fun r => mul_nonneg hB (abs_nonneg (e r)))
        linarith only [hAdd,hPos]
  have hQBound := Analysis.abs_dampedVolterra_response_le_on hA hJQ hQ ht hSource
    (fun s _ => mul_nonneg (hc₀ s) (hSign _)) hJQBound
  have hSum (s : ℝ) (hs : s ∈ Icc 0 t) : (P+Q) s = I s-J s-∫ r in (0 : ℝ)..s,
      c r*a' (X r)*(P+Q) r+(w r-c r)*a (X r) := by
    have hPint : IntervalIntegrable (fun r => c r*a' (X r)*P r+b r*a (X r)) volume 0 s :=
      ((hA.mul hP).add (hb.mul (ha.comp hX))).intervalIntegrable 0 s
    have hQint : IntervalIntegrable (fun r => c r*a' (X r)*Q r+e r*a (X r)) volume 0 s :=
      ((hA.mul hQ).add hF).intervalIntegrable 0 s
    simp only [Pi.add_apply,hEqP s hs,hEqQ s hs]
    rw [← sub_eq_add_neg,sub_sub]
    rw [← intervalIntegral.integral_add hPint hQint]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by dsimp only [A,F,e]; ring)
  have hErr := abs_dissipativeLamperti_firstVariation_error_integrated_le hDa hCa' hSign
    hX hZ hc hw (hP.add hQ) hc₀ ht hLip hLip' hPath hEqX hEqZ hSum
  change |Z t-X t-(P t+Q t)| ≤ _ at hErr
  calc
    _ = |(Z t-X t-(P t+Q t))+Q t| := by congr 1; ring
    _ ≤ |Z t-X t-(P t+Q t)|+|Q t| := abs_add_le _ _
    _ ≤ _ := (add_le_add hErr hQBound).trans_eq (by dsimp only [e]; ring)

/-- The pathwise height derivative leaves a quadratic residual
weighted by the occupation of the autonomous factor. -/
theorem abs_varianceClock_heightVariation_error_le
    {a a' X Z J I u v V P : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hX : Continuous X) (hZ : Continuous Z) (hu : Continuous u) (hv : Continuous v)
    (hV : Continuous V) (hP : Continuous P) (hV₀ : ∀ s, 0 ≤ V s)
    {L K B U ε δ t : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hHeights : ∀ s ∈ Icc 0 t, 0 ≤ u s ∧ u s ≤ U ∧ 0 ≤ v s ∧ v s ≤ U ∧ |v s-u s| ≤ ε)
    (hPath : ∀ s ∈ Icc 0 t, |Z s-X s| ≤ δ)
    (hEqX : ∀ s ∈ Icc 0 t, X s = J s-∫ r in (0 : ℝ)..s, (u r)^2*V r*a (X r))
    (hEqZ : ∀ s ∈ Icc 0 t, Z s = I s-∫ r in (0 : ℝ)..s, (v r)^2*V r*a (Z r))
    (hEqP : ∀ s ∈ Icc 0 t, P s = I s-J s-∫ r in (0 : ℝ)..s,
      (u r)^2*V r*a' (X r)*P r+2*u r*(v r-u r)*V r*a (X r)) :
    |Z t-X t-P t| ≤ (K*U^2*δ^2+4*L*U*δ*ε+2*B*ε^2)*(∫ r in (0 : ℝ)..t,V r) := by
  let c := fun r => (u r)^2*V r
  let w := fun r => (v r)^2*V r
  let b := fun r => 2*u r*(v r-u r)*V r
  have hc : Continuous c := (hu.pow 2).mul hV
  have hw : Continuous w := (hv.pow 2).mul hV
  have hb : Continuous b := ((continuous_const.mul hu).mul (hv.sub hu)).mul hV
  have h := abs_dissipativeLamperti_firstVariation_error_with_linearized_weight_le
    hDa hCa' hSign hX hZ hc hw hb hP (fun r => mul_nonneg (sq_nonneg (u r)) (hV₀ r)) ht hB
    hLip hLip' hBound hPath hEqX hEqZ hEqP
  have hC : (∫ r in (0 : ℝ)..t,c r) ≤ U^2*(∫ r in (0 : ℝ)..t,V r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
      ((continuous_const.mul hV).intervalIntegrable 0 t) (fun r hr =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hHeights r hr).1 (hHeights r hr).2.1 2) (hV₀ r))
  have hDiff : (∫ r in (0 : ℝ)..t,|w r-c r|) ≤ (2*U*ε)*(∫ r in (0 : ℝ)..t,V r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht ((hw.sub hc).abs.intervalIntegrable 0 t)
      ((continuous_const.mul hV).intervalIntegrable 0 t) (fun r hr => ?_)
    obtain ⟨hu₀,huU,hv₀,hvU,hDiff⟩ := hHeights r hr
    rw [show w r-c r = (v r+u r)*(v r-u r)*V r by dsimp only [w,c]; ring,
      abs_mul,abs_mul,abs_of_nonneg (hV₀ r),abs_of_nonneg (add_nonneg hv₀ hu₀)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hvU,huU] : v r+u r ≤ 2*U) hDiff (abs_nonneg _) (by positivity)) (hV₀ r)
  have hRem : (∫ r in (0 : ℝ)..t,|w r-c r-b r|) ≤ ε^2*(∫ r in (0 : ℝ)..t,V r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (((hw.sub hc).sub hb).abs.intervalIntegrable 0 t)
      ((continuous_const.mul hV).intervalIntegrable 0 t) (fun r hr => ?_)
    rw [show w r-c r-b r = (v r-u r)^2*V r by dsimp only [w,c,b]; ring,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (hV₀ r))]
    have hε₂ := pow_le_pow_left₀ (abs_nonneg _) (hHeights r hr).2.2.2.2 2
    rw [sq_abs] at hε₂
    exact mul_le_mul_of_nonneg_right hε₂ (hV₀ r)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hC (by positivity)) (mul_le_mul_of_nonneg_left hDiff (by positivity)))
    (mul_le_mul_of_nonneg_left hRem hB)) (by norm_num)).trans_eq ?_)
  ring

end DufetelleMath.MathematicalFinance
