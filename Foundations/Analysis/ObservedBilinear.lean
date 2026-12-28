/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Reconstruction of bounded maps from a separating family of linear observations. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {X Z Y ι : Type*} {W : ι → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module ℝ (W i)]

private theorem linear_of_separating_observations {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (p : ∀ i, Y → W i) (hp : ∀ i, IsLinearMap ℝ (p i))
    (hExt : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a : ∀ i, U → W i) (ha : ∀ i, IsLinearMap ℝ (a i))
    (f : U → Y) (he : ∀ x i, p i (f x) = a i x) : IsLinearMap ℝ f := by
  constructor
  · intro x x'
    apply hExt
    intro i
    rw [he,(ha i).map_add,(hp i).map_add,he,he]
  · intro c x
    apply hExt
    intro i
    rw [he,(ha i).map_smul,(hp i).map_smul,he]

/-- Linear observations that determine the output identify a bounded linear map
as soon as each datum has a representative with the stated norm bound. -/
theorem exists_continuousLinearMap_of_observations
    (p : ∀ i, Y → W i) (hp : ∀ i, IsLinearMap ℝ (p i))
    (hExt : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a : ∀ i, X → W i) (ha : ∀ i, IsLinearMap ℝ (a i))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ∃ y, ‖y‖ ≤ K*‖x‖ ∧ ∀ i, p i y = a i x) :
    ∃ S : X →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x i, p i (S x) = a i x := by
  choose f hf he using h
  let L := (linear_of_separating_observations p hp hExt a ha f he).mk' f
  exact ⟨L.mkContinuous K hf,L.mkContinuous_norm_le hK hf,he⟩

/-- Separate linearity of the observed data determines a bounded bilinear map.
The observation spaces only need real module structures. -/
theorem exists_continuousBilinearMap_of_observations
    (p : ∀ i, Y → W i) (hp : ∀ i, IsLinearMap ℝ (p i))
    (hExt : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a : ∀ i, X → Z → W i)
    (ha₁ : ∀ i z, IsLinearMap ℝ (fun x => a i x z))
    (ha₂ : ∀ i x, IsLinearMap ℝ (a i x))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x z, ∃ y, ‖y‖ ≤ K*‖x‖*‖z‖ ∧ ∀ i, p i y = a i x z) :
    ∃ S : X →L[ℝ] Z →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x z i, p i (S x z) = a i x z := by
  choose f hf he using h
  have left (z : Z) := linear_of_separating_observations p hp hExt
    (fun i x => a i x z) (fun i => ha₁ i z) (fun x => f x z) (fun x => he x z)
  have right (x : X) := linear_of_separating_observations p hp hExt
    (fun i => a i x) (fun i => ha₂ i x) (f x) (he x)
  let L := LinearMap.mk₂ ℝ f
    (fun x x' z => (left z).map_add x x') (fun c x z => (left z).map_smul c x)
    (fun x z z' => (right x).map_add z z') (fun c x z => (right x).map_smul c z)
  exact ⟨L.mkContinuous₂ K hf,L.mkContinuous₂_norm_le hK hf,he⟩

end DufetelleMath.Analysis
