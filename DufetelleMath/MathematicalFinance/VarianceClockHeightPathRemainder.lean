/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiWeightResidual
import LSV.ScalarPathBracketTime

/-! The uniform path remainder of the first variance-clock height response. -/

open LSV MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The Lamperti height variation has a quadratic residual in the
uniform path norm, weighted by the total occupation of the factor. -/
theorem norm_varianceClock_height_path_remainder_le
    {T : ℝ} (hT : 0 ≤ T) (u v V X Z P J I : C(Icc (0 : ℝ) T,ℝ))
    (hV₀ : ∀ t, 0 ≤ V t) {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (ha' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {L K B U : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hBand : ∀ s, 0 ≤ u s ∧ u s ≤ U ∧ 0 ≤ v s ∧ v s ≤ U) :
    let cl := scalarTimeClamp T hT
    (∀ t, X t = J t-∫ s in (0 : ℝ)..(t : ℝ),(u (cl s))^2*V (cl s)*a (X (cl s))) →
    (∀ t, Z t = I t-∫ s in (0 : ℝ)..(t : ℝ),(v (cl s))^2*V (cl s)*a (Z (cl s))) →
    (∀ t, P t = I t-J t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (cl s))^2*V (cl s)*a' (X (cl s))*P (cl s)+2*u (cl s)*(v (cl s)-u (cl s))*V (cl s)*a (X (cl s))) →
    ‖Z-X-P‖ ≤ ((K*U^2+4*L*U+2*B)*(∫ s in (0 : ℝ)..T,V (cl s)))*(‖v-u‖^2+‖Z-X‖^2) := by
  intro cl hX hZ hP
  let C := K*U^2+4*L*U+2*B
  let A := fun t : ℝ => ∫ s in (0 : ℝ)..t,V (cl s)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA (t : ℝ) (ht : 0 ≤ t) : 0 ≤ A t :=
    intervalIntegral.integral_nonneg_of_forall ht (fun s => hV₀ (cl s))
  have hcV : Continuous (fun s => V (cl s)) := V.continuous.comp cl.continuous
  have hPrefix (t : Icc (0 : ℝ) T) : A t.val ≤ A T := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcV.intervalIntegrable 0 t.val) (hcV.intervalIntegrable t.val T)
    have hN := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.2.2 (fun s => hV₀ (cl s))
    change A t.val+(∫ s in t.val..T,V (cl s)) = A T at he
    linarith only [he,hN]
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC (hA T hT)) (by positivity))).mpr
  intro t
  have hClamp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) : (cl s : ℝ) = s :=
    scalarTimeClamp_value T hT s ⟨hs.1,hs.2.trans t.2.2⟩
  have hclt : cl t.val = t := Subtype.ext (hClamp t.val ⟨t.2.1,le_rfl⟩)
  have hBox (s : ℝ) (_ : s ∈ Icc (0 : ℝ) t.val) :
      0 ≤ u (cl s) ∧ u (cl s) ≤ U ∧ 0 ≤ v (cl s) ∧ v (cl s) ≤ U ∧ |v (cl s)-u (cl s)| ≤ ‖v-u‖ := by
    obtain ⟨hu₁,hu₂,hv₁,hv₂⟩ := hBand (cl s)
    refine ⟨hu₁,hu₂,hv₁,hv₂,?_⟩
    exact (v-u).norm_coe_le_norm (cl s)
  have hDiff (s : ℝ) (_ : s ∈ Icc (0 : ℝ) t.val) : |Z (cl s)-X (cl s)| ≤ ‖Z-X‖ :=
    (Z-X).norm_coe_le_norm (cl s)
  have hX' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) := by
    have he := hX (cl s)
    rw [hClamp s hs] at he
    exact he
  have hZ' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) := by
    have he := hZ (cl s)
    rw [hClamp s hs] at he
    exact he
  have hP' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) := by
    have he := hP (cl s)
    rw [hClamp s hs] at he
    exact he
  have he := abs_varianceClock_heightVariation_error_le hDa ha' hSign
    (X.continuous.comp cl.continuous) (Z.continuous.comp cl.continuous)
    (u.continuous.comp cl.continuous) (v.continuous.comp cl.continuous)
    hcV (P.continuous.comp cl.continuous) (fun s => hV₀ (cl s))
    t.2.1 hB hU (norm_nonneg _) hL hK hLip hLip' hBound hBox hDiff hX' hZ' hP'
  simp only [Function.comp_apply] at he
  change |Z (cl t.val)-X (cl t.val)-P (cl t.val)| ≤ _ at he
  rw [hclt] at he
  have hCross : ‖Z-X‖*‖v-u‖ ≤ ‖v-u‖^2+‖Z-X‖^2 := by
    nlinarith only [sq_nonneg (‖Z-X‖-‖v-u‖)]
  have hCoef : K*U^2*‖Z-X‖^2+4*L*U*‖Z-X‖*‖v-u‖+2*B*‖v-u‖^2 ≤
      C*(‖v-u‖^2+‖Z-X‖^2) := by
    rw [show 4*L*U*‖Z-X‖*‖v-u‖ = (4*L*U)*(‖Z-X‖*‖v-u‖) by ring]
    have h := mul_le_mul_of_nonneg_left hCross (show 0 ≤ 4*L*U by positivity)
    dsimp only [C]
    nlinarith only [h,mul_nonneg (show 0 ≤ K*U^2 by positivity) (sq_nonneg ‖v-u‖),
      mul_nonneg (show 0 ≤ 2*B by positivity) (sq_nonneg ‖Z-X‖)]
  change |Z t-X t-P t| ≤ (C*A T)*(‖v-u‖^2+‖Z-X‖^2)
  calc
    _ ≤ (K*U^2*‖Z-X‖^2+4*L*U*‖Z-X‖*‖v-u‖+2*B*‖v-u‖^2)*A t.val := he
    _ ≤ (C*(‖v-u‖^2+‖Z-X‖^2))*A t.val := mul_le_mul_of_nonneg_right hCoef (hA t.val t.2.1)
    _ ≤ (C*(‖v-u‖^2+‖Z-X‖^2))*A T := mul_le_mul_of_nonneg_left (hPrefix t) (by positivity)
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
