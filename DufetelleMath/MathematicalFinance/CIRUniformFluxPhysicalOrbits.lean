/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRUniformFluxPriceSpace

/-! Read strong translation jets from the uniformly localized physical flux data. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H[" j "]" => (Lp ℝ 2 μ[j] : Type)
local notation "F[" j "]" => (Lp (H[j] × H[j]) 2 τ : Type)
local notation "U" => cirUniformFluxDataFamily (T := T) ν₀ hr heavy
local notation "P[" n "]" => cirUniformFluxPriceSpace (T := T) ν₀ hr heavy n
local notation "E" => cirUniformFluxValueTest (T := T) ν₀ hr heavy
local notation "D" => cirUniformFluxWeakDerivativeTest (T := T) ν₀ hr heavy

private theorem uniformFluxValueTest_apply (j : ℤ) (vert : Bool) (φ : cirInteriorTests) (u : U) :
    let C : (H[j] × H[j]) →L[ℝ] H[j] := if vert then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _
    E (j,vert,φ) u = ((cirFluxWeakTest hν hr (j : ℝ) heavy φ).comp C).compLpL 2 τ (u.val j) := by
  cases vert <;> rfl

private theorem uniformFluxDerivativeTest_apply (j : ℤ) (vert : Bool) (φ : cirInteriorTests) (u : U) :
    let C : (H[j] × H[j]) →L[ℝ] H[j] := if vert then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _
    D (j,vert,φ) u = ((cirFluxNegativePriceTest hν hr (j : ℝ) heavy φ).comp C).compLpL 2 τ (u.val j) := by
  cases vert <;> rfl

/-- The order-by-order global weak tests induce the local Bochner derivative chain. -/
theorem cirUniformFluxPriceSpace_localWeakDerivative (n : ℕ) (u : P[n]) (i : Fin n) (j : ℤ) :
    cirBochnerFluxHasWeakPriceDerivative (j : ℝ) heavy ((u.val i.castSucc).val j) ((u.val i.succ).val j) := by
  have hMem : u.val ∈ weakFiniteJetGraph n E D := u.prop
  have h := (mem_weakFiniteJetGraph_iff n E D u.val).mp hMem i
  apply cirBochnerFluxHasWeakPriceDerivative_of_tests hν hr (j : ℝ) heavy
  intro C hC φ
  rcases hC with rfl | rfl
  · exact (uniformFluxValueTest_apply hν hr heavy j false φ (u.val i.succ)).symm.trans
      ((h (j,false,φ)).trans (uniformFluxDerivativeTest_apply hν hr heavy j false φ (u.val i.castSucc)))
  · exact (uniformFluxValueTest_apply hν hr heavy j true φ (u.val i.succ)).symm.trans
      ((h (j,true,φ)).trans (uniformFluxDerivativeTest_apply hν hr heavy j true φ (u.val i.castSucc)))

/-- The finite chain of weak derivatives controls the norm of every strong orbit derivative. -/
theorem cirBochnerFluxOrbit_norm_le_of_finChain (n : ℕ) (j : ℤ) (v : Fin (n+1) → F[j])
    {B : ℝ} (hB : ∀ i, ‖v i‖ ≤ B)
    (hWeak : ∀ i : Fin n, cirBochnerFluxHasWeakPriceDerivative (j : ℝ) heavy (v i.castSucc) (v i.succ)) :
    let orb := fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr (j : ℝ) heavy d (v 0)
    ContDiff ℝ n orb ∧ ∀ k ≤ n, ‖iteratedDeriv k orb 0‖ ≤ B := by
  intro orb
  let w (k : ℕ) : F[j] := v ⟨min k n,Nat.lt_succ_of_le (min_le_right k n)⟩
  have he (k : ℕ) (hk : k ≤ n) : w k = v ⟨k,Nat.lt_succ_of_le hk⟩ :=
    congrArg v (Fin.ext (min_eq_left hk))
  have hW (k : ℕ) (hk : k < n) : cirBochnerFluxHasWeakPriceDerivative (j : ℝ) heavy (w k) (w (k+1)) :=
    Eq.mpr (congrArg₂ (cirBochnerFluxHasWeakPriceDerivative (j : ℝ) heavy) (he k hk.le)
      (he (k+1) (Nat.succ_le_of_lt hk))) (hWeak ⟨k,hk⟩)
  let shift (z : F[j]) := fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr (j : ℝ) heavy d z
  have h0 : w 0 = v 0 := he 0 (Nat.zero_le n)
  have hOrb : shift (w 0) = orb := congrArg shift h0
  have h := contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain hν hr (j : ℝ) heavy w n hW
  refine ⟨hOrb ▸ h.1,fun k hk => ?_⟩
  have hValue : iteratedDeriv k (shift (w 0)) 0 = w k :=
    (congrFun (h.2 k hk) 0).trans (DFunLike.congr_fun
      (cirBochnerPriceShiftFluxPair_zero (T := T) hν hr (j : ℝ) heavy) (w k))
  have hCover : iteratedDeriv k orb 0 = v ⟨k,Nat.lt_succ_of_le hk⟩ :=
    (congrArg (fun z : ℝ → F[j] => iteratedDeriv k z 0) hOrb).symm.trans (hValue.trans (he k hk))
  exact (congrArg norm hCover).le.trans (hB ⟨k,Nat.lt_succ_of_le hk⟩)

/-- The physical flux orbit at every center is smooth through the global weak jet order, with the same bound. -/
theorem cirUniformFluxPriceSpace_localOrbit (n : ℕ) (u : P[n]) (j : ℤ) :
    let f := (u.val 0).val j
    let orb := fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr (j : ℝ) heavy d f
    ContDiff ℝ n orb ∧ ∀ k ≤ n, ‖iteratedDeriv k orb 0‖ ≤ ‖u‖ := by
  let v (i : Fin (n+1)) : F[j] := (u.val i).val j
  have hv (i : Fin (n+1)) : ‖v i‖ ≤ ‖u‖ :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (u.val i).val j).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero u.val i)
  exact cirBochnerFluxOrbit_norm_le_of_finChain hν hr heavy n j v hv
    (fun i => cirUniformFluxPriceSpace_localWeakDerivative hν hr heavy n u i j)

end DufetelleMath.MathematicalFinance
