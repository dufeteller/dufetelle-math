/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ObservedBilinear

/-! Reconstruction of an affine state dependence from separating observations. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {X Z Y ι : Type*} {W : ι → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

private theorem norm_sub_zero_of_affine_growth (f : Z → Y)
    (hs : ∀ (t : ℝ) (z : Z), f (t • z) - f 0 = t • (f z - f 0))
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (h : ∀ z, ‖f z‖ ≤ A*(R+‖z‖)) (z : Z) :
    ‖f z - f 0‖ ≤ A*‖z‖ := by
  by_contra! hgt
  let d := ‖f z - f 0‖ - A*‖z‖
  let B := A*R + ‖f 0‖
  have hd : 0 < d := sub_pos.mpr hgt
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hA hR) (norm_nonneg _)
  let t := (B+1)/d
  have ht : 0 ≤ t := div_nonneg (add_nonneg hB zero_le_one) hd.le
  have htd : t*d ≤ B := by
    unfold d
    rw [mul_sub,sub_le_iff_le_add,← Real.norm_of_nonneg ht,← norm_smul,← hs]
    refine (norm_sub_le _ _).trans ((add_le_add_left (h _) _).trans_eq ?_)
    rw [norm_smul,mul_add,mul_left_comm A ‖t‖,add_right_comm]
  exact (lt_add_one B).not_ge ((div_mul_cancel₀ _ hd.ne').symm.le.trans htd)

/-- For data linear in the perturbation and affine in the state, the constant
and bilinear parts have separate operator bounds. Dilating the state removes
the reference cost from the bound on the bilinear part. -/
theorem exists_continuousAffineBilinear_of_observations
    (p : ∀ i, Y → W i) (hp : ∀ i, IsLinearMap ℝ (p i))
    (hExt : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a : ∀ i, X → Z → W i)
    (ha₁ : ∀ i z, IsLinearMap ℝ (fun x => a i x z))
    (ha₂ : ∀ i x, IsLinearMap ℝ (fun z => a i x z - a i x 0))
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (h : ∀ x z, ∃ y, ‖y‖ ≤ K*‖x‖*(R+‖z‖) ∧ ∀ i, p i y = a i x z) :
    ∃ (L : X →L[ℝ] Y) (F : X →L[ℝ] Z →L[ℝ] Y),
      ‖L‖ ≤ K*R ∧ ‖F‖ ≤ K ∧ ∀ x z i, p i (L x + F x z) = a i x z := by
  choose f hf he using h
  have h₀ (x : X) : ‖f x 0‖ ≤ K*R*‖x‖ := by
    simpa only [norm_zero,add_zero,mul_right_comm K ‖x‖ R] using hf x 0
  have hl := exists_continuousLinearMap_of_observations p hp hExt
    (fun i x => a i x 0) (fun i => ha₁ i 0) (mul_nonneg hK hR)
    (fun x => ⟨f x 0,h₀ x,he x 0⟩)
  have hs (x : X) (t : ℝ) (z : Z) : f x (t • z) - f x 0 = t • (f x z - f x 0) := by
    apply hExt
    intro i
    rw [(hp i).map_sub,(hp i).map_smul,(hp i).map_sub,he,he,he]
    exact (ha₂ i x).map_smul t z
  have hb (x : X) (z : Z) : ‖f x z - f x 0‖ ≤ K*‖x‖*‖z‖ :=
    norm_sub_zero_of_affine_growth (f x) (hs x) (mul_nonneg hK (norm_nonneg x)) hR (hf x) z
  have ha (i : ι) (z : Z) : IsLinearMap ℝ (fun x => a i x z - a i x 0) := by
    let l (w : Z) := (ha₁ i w).mk' (fun x => a i x w)
    exact (l z - l 0).isLinear
  have hF := exists_continuousBilinearMap_of_observations p hp hExt
    (fun i x z => a i x z - a i x 0) ha ha₂ hK
    (fun x z => ⟨f x z - f x 0,hb x z,fun i => by rw [(hp i).map_sub,he,he]⟩)
  refine hl.elim fun L hL => hF.elim fun F hF' => ⟨L,F,hL.1,hF'.1,fun x z i => ?_⟩
  rw [(hp i).map_add,hL.2,hF'.2,add_sub_cancel]

end DufetelleMath.Analysis
