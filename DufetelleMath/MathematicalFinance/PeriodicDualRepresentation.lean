/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyNegativeSobolev
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A bounded linear representation of the periodic negative Sobolev dual. -/

open MeasureTheory LSV
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance

private theorem exists_dual_representation {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : E ≃L[ℝ] H) (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) :
    ∃ B : (V →L[ℝ] ℝ) →L[ℝ] H, ∀ (f : V →L[ℝ] ℝ) (v : V),
      ⟪B f, e v⟫_ℝ = f v := by
  let W := V.comap e.symm.toLinearEquiv.toLinearMap
  have hW : IsClosed (W : Set H) := hV.preimage e.symm.continuous
  let _ : CompleteSpace W := hW.completeSpace_coe
  let F : W →L[ℝ] E := e.symm.toContinuousLinearMap.comp W.subtypeL
  let R : H →L[ℝ] V :=
    (F.codRestrict V (fun w => w.property)).comp W.orthogonalProjectionOnto
  let ext : (V →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ H V ℝ).flip R
  let riesz : (H →L[ℝ] ℝ) ≃L[ℝ] H := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv
  refine ⟨riesz.toContinuousLinearMap.comp ext, fun f v => ?_⟩
  change ⟪(InnerProductSpace.toDual ℝ H).symm (f.comp R), e v⟫_ℝ = f v
  rw [InnerProductSpace.toDual_symm_apply]
  change f (R (e v)) = f v
  have hv : e (v : E) ∈ W := by
    change e.symm (e (v : E)) ∈ V
    rw [e.symm_apply_apply]
    exact v.property
  let w : W := ⟨e (v : E), hv⟩
  congr 1
  apply Subtype.ext
  change e.symm ((W.orthogonalProjectionOnto (w : H) : W) : H) = (v : E)
  rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact e.symm_apply_apply v

/-- The periodic H⁻¹ dual has a bounded linear lifting to three real L²
fields. This fixed lifting can be applied to an entire Bochner source curve.
The signs of the last two components can be reversed to write the source
as a value plus a distributional divergence. -/
theorem exists_periodicSobolevHminusOne_representation (Lx Ly : ℝ) :
    let X := PeriodicRectangleL2 Lx Ly
    ∃ B : periodicSobolevHminusOne Lx Ly →L[ℝ] (X × X × X),
      ∀ (f : periodicSobolevHminusOne Lx Ly) (v : periodicSobolevH1 Lx Ly),
        f v = ⟪(B f).1, v.val.1⟫_ℝ +
          ⟪(B f).2.1, v.val.2.1⟫_ℝ + ⟪(B f).2.2, v.val.2.2⟫_ℝ := by
  intro X
  let T := WithLp 2 (X × X)
  let a : T ≃L[ℝ] X × X := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  let b : WithLp 2 (X × T) ≃L[ℝ] X × T := WithLp.prodContinuousLinearEquiv 2 ℝ X T
  let c := b.trans ((ContinuousLinearEquiv.refl ℝ X).prodCongr a)
  let V := periodicSobolevH1 Lx Ly
  have hc : IsClosed (V : Set (X × X × X)) := Submodule.isClosed_topologicalClosure _
  obtain ⟨B,hB⟩ := exists_dual_representation c.symm V hc
  refine ⟨c.toContinuousLinearMap.comp B, fun f v => ?_⟩
  have he := (hB f v).symm
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at he
  exact he.trans (add_assoc _ _ _).symm

end DufetelleMath.MathematicalFinance
