/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetAgreement
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootNorm
import DufetelleMath.MathematicalFinance.CIRHeavyPivotSqrtFactor

/-! Uniform-in-time control of common orders of the light square-root fibre. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirAgreementTimePriceGraphGroup cirAgreementTimePriceGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "μ[" j "," b "]" => cirEnergyMeasure ν rate (j : ℝ) b
local notation "U[" j "," b "]" => cirClosedEnergyGraph_component ν rate μ[j,b] 0
local notation "G[" j "," b "]" => timeContinuousImageGraph hT U[j,b]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Q[" j "]" => cirHeavyPivotSqrtFactor hν hr (j : ℝ)
local notation "L[" j "]" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) false false
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) false
local notation "R[" j "]" => cirTimeEnergy_restrictHeavy hν hr (j : ℝ) hT

/-- Almost everywhere in time, the square-root light energy observation equals
the bounded heavy pivot observation of the continuous trace. -/
theorem cirLightSquareRootFibre_eq_heavyPivot_ae (i : ℝ)
    [IsLocallyFiniteMeasure μ[i,false]] [IsLocallyFiniteMeasure μ[i,true]]
    (v : G[i,false]) (w : G[i,true]) (he : v = R[i] w) :
    ∀ᵐ t ∂τ, L[i] (v.val.2 t) = Q[i] (w.val.1 (clampTimeInterval hT t)) := by
  subst v
  have h := (mem_timeContinuousImageGraph_iff hT U[i,false] (R[i] w).val.1 (R[i] w).val.2).mp
    (R[i] w).prop
  filter_upwards [h] with t ht
  apply Lp.ext
  let r := clampTimeInterval hT t
  have hu : U[i,false] ((R[i] w).val.2 t) =ᵐ[μ[i,false]] w.val.1 r := by
    rw [← ht]
    exact cirTimeEnergy_restrictHeavy_pivot_ae hν hr i hT w r
  filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr i false false ((R[i] w).val.2 t),
    cirHeavyPivotSqrtFactor_ae hν hr i (w.val.1 r),hu] with z h₀ h₁ hz
  exact h₀.trans ((congrArg (Real.sqrt z.2 * ·) hz).trans h₁.symm)

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "B[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" n "," u "," i "]" => cirWeakEnergyJetSquareRootFibre hν hr hT false (n+1) (u).val.1 i
local notation "W[" n "," u "," i "," k "]" => cirEnergyJetCoord hν hr hT true n k i (u).val.2

/-- Common orders of the light fibre can use the continuous heavy trace at almost
every date, simultaneously with the energy representative. -/
theorem cirPairedEnergyJet_lightSquareRootFibre_eq_heavyPivot_ae (n : ℕ) (u : P[n])
    (i : ℤ) (k : Fin (n+1)) :
    ∀ᵐ t ∂τ, J[n,u,i] k.castSucc.castSucc t =
      S[i] (Q[i] ((W[n,u,i,k]).val.1 (clampTimeInterval hT t))) := by
  have hpair := cirPairedEnergyJet_restrictHeavy hν hr hT n u i k
  have he := cirLightSquareRootFibre_eq_heavyPivot_ae hν hr hT (i : ℝ)
    (cirEnergyJetCoord hν hr hT false (n+1) k.castSucc i u.val.1) (W[n,u,i,k]) hpair
  filter_upwards [cirWeakEnergyJetSquareRootFibre_ae hν hr hT false (n+1) u.val.1,he] with t ht ht'
  exact (ht i k.castSucc).1.trans (congrArg S[i] ht')

/-- In the light square-root fibre all derivatives common to both weights are
uniformly bounded in time, with constant one for the physical paired norm. -/
theorem norm_cirPairedEnergyJet_lightSquareRootFibre_ae (n : ℕ) (u : P[n])
    (i : ℤ) (d : Fin (n+3)) (hd : d.val ≤ n) :
    ∀ᵐ t ∂τ, ‖J[n,u,i] d t‖ ≤ B[n,u] := by
  let k : Fin (n+1) := ⟨d.val,Nat.lt_succ_of_le hd⟩
  have hk : d = k.castSucc.castSucc := Fin.ext rfl
  have hb : ‖W[n,u,i,k]‖ ≤ B[n,u] :=
    (norm_cirEnergyJetCoord_le hν hr hT true n u.val.2 i k).trans (le_max_right _ _)
  filter_upwards [cirPairedEnergyJet_lightSquareRootFibre_eq_heavyPivot_ae hν hr hT n u i k] with t ht
  have he := (congrArg (fun l => J[n,u,i] l t) hk).trans ht
  rw [he,(S[i]).norm_map]
  let w := W[n,u,i,k]
  let z := w.val.1 (clampTimeInterval hT t)
  have hz : ‖z‖ ≤ B[n,u] := (ContinuousMap.norm_coe_le_norm w.val.1 _).trans
    ((le_max_left _ _ : ‖w.val.1‖ ≤ ‖w‖).trans hb)
  exact ((Q[i]).le_opNorm z).trans ((mul_le_mul_of_nonneg_right
    (norm_cirHeavyPivotSqrtFactor_le hν hr i) (norm_nonneg z)).trans ((one_mul _).le.trans hz))

end DufetelleMath.MathematicalFinance
