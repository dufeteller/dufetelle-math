/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMomentExpansion

/-! Reconstruction of the analytic profiles from two observed scalar jets with common bounds. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV

variable {X Y Ω ι Θ κ : Type} {W : ι → Type}
  (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
  (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
  (D : @PointwiseBanachAlgebraData Y Ω δ.1 δ.2)
  (p : ∀ j, Θ → κ → Y → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)

/-- The same pair of operators realizes all traces, gives the analytic ratio and
its square root and controls the physical denominators on the common ball. -/
def HasCIRObservedExpansion : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ P Q : X →L[ℝ] Y, ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    HasCIRRelativeMomentExpansion D P Q ∧
    ∀ x : X, (D.bound : ℝ) * max K L * ‖x‖ ≤ 1/2 → ∀ t : Ω,
      (1/2 ≤ 1 + D.eval (P x) t ∧ 1 + D.eval (P x) t ≤ 3/2) ∧
      (1/2 ≤ 1 + D.eval (Q x) t ∧ 1 + D.eval (Q x) t ≤ 3/2)

theorem cirObservedExpansion_of_traces [hc : letI := δ.1; CompleteSpace Y] [Nonempty Ω]
    (ha : HasBoundedLinearMomentTraces σ δ p a K)
    (hb : HasBoundedLinearMomentTraces σ δ p b L) :
    HasCIRObservedExpansion σ δ D p a b K L := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨P,hP,ep⟩ := ha
  obtain ⟨Q,hQ,eq⟩ := hb
  refine ⟨P,Q,hP,hQ,ep,eq,hasCIRRelativeMomentExpansion D P Q,?_⟩
  intro x hx t
  exact ⟨cirRelativeMoment_bounds D P (hP.trans (le_max_left K L)) hx t,
    cirRelativeMoment_bounds D Q (hQ.trans (le_max_right K L)) hx t⟩

end DufetelleMath.MathematicalFinance
