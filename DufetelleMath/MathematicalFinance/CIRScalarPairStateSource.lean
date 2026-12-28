/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPairSource

/-! Reconstruction of a physical source linear in two scalar entries and in the state. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {X Z Y : Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (ρ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (R : X → X → Z → Y → Prop) (K : ℝ)

/-- The two multiplier slots form a single input, with the maximum norm. -/
def HasBoundedScalarPairStateSource : Prop :=
  letI := σ.1
  letI := σ.2
  letI := ρ.1
  letI := ρ.2
  letI := δ.1
  letI := δ.2
  ∃ S : (X × X) →L[ℝ] Z →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ z p x, R z p x (S (z,p) x)

theorem hasBoundedScalarPairStateSource_of_combination (hK : 0 ≤ K)
    (h : letI := σ.1; letI := ρ.1; letI := δ.1; ∀ z p x, ∃ U, R z p x U ∧ ‖U‖ ≤ K*max ‖z‖ ‖p‖*‖x‖)
    (hl : letI := σ.1; letI := σ.2; letI := δ.1; letI := δ.2;
      ∀ ⦃z p w q x U V W⦄, R z p x U → R w q x V → ∀ a r : ℝ,
        R (a • z + r • w) (a • p + r • q) x W → W = a • U + r • V)
    (hr : letI := ρ.1; letI := ρ.2; letI := δ.1; letI := δ.2;
      ∀ ⦃z p x y U V W⦄, R z p x U → R z p y V → ∀ a r : ℝ,
        R z p (a • x + r • y) W → W = a • U + r • V) :
    HasBoundedScalarPairStateSource σ ρ δ R K := by
  let _ := σ.1
  let _ := σ.2
  let _ := ρ.1
  let _ := ρ.2
  let _ := δ.1
  let _ := δ.2
  let L (w : X × X) := R w.1 w.2
  have he (x : Z) : RespectsLinearCombinations (fun w => L w x) := by
    intro w w' u v t hu hv a r ht
    exact hl hu hv a r ht
  have hf (w : X × X) : RespectsLinearCombinations (L w) := by
    intro x x' u v t hu hv a r ht
    exact hr hu hv a r ht
  have hb (w : X × X) (x : Z) : ∃ U, ‖U‖ ≤ K*‖w‖*‖x‖ ∧ L w x U := by
    obtain ⟨U,hU,H⟩ := h w.1 w.2 x
    exact ⟨U,H,hU⟩
  obtain ⟨S,hS,eS⟩ := exists_continuousBilinearMap_of_relation he hf hK hb
  exact ⟨S,hS,fun z p => eS (z,p)⟩

end DufetelleMath.MathematicalFinance
