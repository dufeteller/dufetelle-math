/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakFiniteJetGraph

/-! A weak finite jet with its completeness and bounded assembly certificates. -/

open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The carrier and its two basic facts, with the same ambient norm. -/
structure WeakFiniteJetPackage (n : ℕ) (value derivTest : ι → E →L[ℝ] F) where
  carrier : Submodule ℝ (lp (fun _ : Fin (n+1) => E) ⊤)
  complete : CompleteSpace carrier
  assemble (u : Fin (n+1) → E) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k, ‖u k‖ ≤ B)
    (hweak : ∀ (k : Fin n) (p : ι), value p (u k.succ) = derivTest p (u k.castSucc)) :
    ∃ U : carrier, ‖U‖ ≤ B ∧ ∀ k, U.val k = u k

/-- The jet carries the inherited norm of the compatible coordinates. -/
noncomputable def WeakFiniteJetPackage.normedGroup {n : ℕ} {value derivTest : ι → E →L[ℝ] F}
    (J : WeakFiniteJetPackage n value derivTest) : NormedAddCommGroup (J.carrier : Type _) :=
  J.carrier.normedAddCommGroup

/-- The jet carries the scalar action of its closed submodule. -/
noncomputable def WeakFiniteJetPackage.normedSpace {n : ℕ} {value derivTest : ι → E →L[ℝ] F}
    (J : WeakFiniteJetPackage n value derivTest) : @NormedSpace ℝ (J.carrier : Type _) _ J.normedGroup.toSeminormedAddCommGroup :=
  J.carrier.normedSpace

/-- Bounded evaluation of one derivative in the finite jet. -/
noncomputable def WeakFiniteJetPackage.evalCLM {n : ℕ} {value derivTest : ι → E →L[ℝ] F}
    (J : WeakFiniteJetPackage n value derivTest) (k : Fin (n+1)) : (J.carrier : Type _) →L[ℝ] E :=
  (lp.evalCLM ℝ (fun _ : Fin (n+1) => E) ⊤ k).comp J.carrier.subtypeL

/-- The closed compatible weak jet graph with its canonical certificates. -/
noncomputable def weakFiniteJetPackage [CompleteSpace E] (n : ℕ) (value derivTest : ι → E →L[ℝ] F) :
    WeakFiniteJetPackage n value derivTest :=
  ⟨weakFiniteJetGraph n value derivTest, completeSpace_weakFiniteJetGraph n value derivTest,
    exists_weakFiniteJetGraph_of_bound n value derivTest⟩

end DufetelleMath.Analysis
