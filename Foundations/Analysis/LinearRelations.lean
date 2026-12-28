/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Reconstruction of bounded linear and bilinear maps represented by a relation. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every realization of a linear combination has the prescribed value. -/
def RespectsLinearCombinations (R : X → Y → Prop) : Prop :=
  ∀ ⦃x x' y y' w⦄, R x y → R x' y' → ∀ a b : ℝ, R (a • x + b • x') w → w = a • y + b • y'

theorem RespectsLinearCombinations.linear {R : X → Y → Prop} (hc : RespectsLinearCombinations R)
    {f : X → Y} (hf : ∀ x, R x (f x)) : IsLinearMap ℝ f := by
  constructor
  · intro x x'
    simpa only [one_smul] using hc (hf x) (hf x') 1 1 (hf _)
  · intro a x
    simpa only [zero_smul,add_zero] using hc (hf x) (hf x) a 0 (hf _)

/-- A bound on one witness per input suffices if all realizations respect
linear combinations. The resulting operator has the same bound. -/
theorem exists_continuousLinearMap_of_relation {R : X → Y → Prop} {K : ℝ}
    (hc : RespectsLinearCombinations R) (hK : 0 ≤ K)
    (h : ∀ x, ∃ y, ‖y‖ ≤ K*‖x‖ ∧ R x y) :
    ∃ S : X →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x, R x (S x) := by
  choose f hf he using h
  let L := (hc.linear he).mk' f
  exact ⟨L.mkContinuous K hf,L.mkContinuous_norm_le hK hf,he⟩

/-- Separate compatibility with combinations and the product estimate
give a bounded bilinear realization of a two-input relation. -/
theorem exists_continuousBilinearMap_of_relation {R : X → Z → Y → Prop} {K : ℝ}
    (hl : ∀ z, RespectsLinearCombinations (fun x => R x z))
    (hr : ∀ x, RespectsLinearCombinations (R x)) (hK : 0 ≤ K)
    (h : ∀ x z, ∃ y, ‖y‖ ≤ K*‖x‖*‖z‖ ∧ R x z y) :
    ∃ S : X →L[ℝ] Z →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x z, R x z (S x z) := by
  choose f hf he using h
  have left (z : Z) := (hl z).linear (f := fun x => f x z) (fun x => he x z)
  have right (x : X) := (hr x).linear (f := f x) (he x)
  let L := LinearMap.mk₂ ℝ f
    (fun x x' z => (left z).map_add x x') (fun a x z => (left z).map_smul a x)
    (fun x z z' => (right x).map_add z z') (fun a x z => (right x).map_smul a z)
  exact ⟨L.mkContinuous₂ K hf,L.mkContinuous₂_norm_le hK hf,he⟩

end DufetelleMath.Analysis
