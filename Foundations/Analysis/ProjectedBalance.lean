/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectedTestMaps
import Foundations.Analysis.ProjectedOrbitInverse

/-! Equivalence of the observed row and the scalar equation under a
known forcing. The cancellation is independent of the pivot choices. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

section Test
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V)

local notation "Y" => (V →L[ℝ] ℝ)
local notation "Z" => ((W : Type _) →L[ℝ] ℝ)

theorem submoduleTestAdjoint_balance (D : V →L[ℝ] V)
    (f a n : Y) (l r : Z) (p : W → ℝ)
    (hf : f + n = a) (hn : ∀ v : W, n (D v.val) = p v - r v) :
    submoduleTestAdjoint W D f = l + r ↔ ∀ v : W, a (D v.val) = l v + p v := by
  have he (v : W) : f (D v.val) + (p v - r v) = a (D v.val) := by
    rw [← hn]
    exact DFunLike.congr_fun hf _
  constructor
  · intro h v
    have hh : f (D v.val) = l v + r v := DFunLike.congr_fun h v
    linarith only [hh,he v]
  · intro h
    ext v
    change f (D v.val) = l v + r v
    linarith only [h v,he v]

end Test

theorem HasCausalGraphInverse.congr {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (J : V →L[ℝ] Y) {k : ℝ}
    {P Q : Lp Y 2 (volume.restrict (Ioc 0 T)) →
      zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0 → Prop}
    (h : HasCausalGraphInverse J P k) (he : ∀ f u, P f u ↔ Q f u) :
    HasCausalGraphInverse J Q k := by
  obtain ⟨L,hl,hr⟩ := h
  exact ⟨L,fun f u => (he f u).symm.trans (hl f u),hr⟩

end DufetelleMath.Analysis
