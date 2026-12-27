/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearRelations
import DufetelleMath.MathematicalFinance.CIRPairedMomentTraces
import DufetelleMath.MathematicalFinance.CIRPairedFluxJetSources

/-! Reconstruction of a physical source linear in two scalar entries. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Operator on a pair of scalar data with the prescribed realizations. -/
def HasBoundedScalarPairSource {X Y : Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (R : X → X → Y → Prop) (K : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ S : (X × X) →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ z p, R z p (S (z,p))

theorem hasBoundedScalarPairSource_of_combination {X Y : Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (R : X → X → Y → Prop) (K : ℝ) (hK : 0 ≤ K)
    (h : letI := σ.1; letI := δ.1; ∀ z p, ∃ U, R z p U ∧ ‖U‖ ≤ K*max ‖z‖ ‖p‖)
    (hc : letI := σ.1; letI := σ.2; letI := δ.1; letI := δ.2;
      ∀ ⦃z p w q U V W⦄, R z p U → R w q V → ∀ a r : ℝ,
        R (a • z + r • w) (a • p + r • q) W → W = a • U + r • V) :
    HasBoundedScalarPairSource σ δ R K := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let L (x : X × X) := R x.1 x.2
  have he : RespectsLinearCombinations L := by
    intro x x' u v w hu hv a r hw
    exact hc hu hv a r hw
  have hb (x : X × X) : ∃ U, ‖U‖ ≤ K*‖x‖ ∧ L x U := by
    obtain ⟨U,hU,H⟩ := h x.1 x.2
    exact ⟨U,H,hU⟩
  obtain ⟨S,hS,eS⟩ := exists_continuousLinearMap_of_relation he hK hb
  exact ⟨S,hS,fun z p => eS (z,p)⟩

end DufetelleMath.MathematicalFinance
