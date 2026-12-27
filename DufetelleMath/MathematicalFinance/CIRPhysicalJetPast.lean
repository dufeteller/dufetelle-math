/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetLinearMaps
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetInitialInterval
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetOperator

/-! Restriction in time of all coordinates of a two-weight physical solution. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "K[" s "," w "]" => cirJetFluxFamily (T := s) hν hr w
local notation "F[" w "," f "," j "]" => cirJetFluxAt hν hr w f j
local notation "U[" R "," f "," j "]" => ((R) j).solve F[true,f,j]
local notation "G[" j "," w "]" => cirPhysicalJetTimeGraph ν rate (j : ℝ) T w

variable {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hT : 0 ≤ T)
local notation "H[" j "," w "]" => cirPhysicalJetPivot ν rate (j : ℝ) w
local notation "A[" j "," w "]" =>
  cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) w) 0
local notation "τ" => cirPhysicalJetTime t
local notation "C[" h "," w "," n "," i "," j "," u "]" => cirEnergyJetCoord hν hr h w n i j u

/-- Agreement of physical fluxes on a past interval, without any condition on future values. -/
def CIRJetFluxPast (f₀ : K[T,false]) (g₀ : K[t,false]) (f₁ : K[T,true]) (g₁ : K[t,true]) : Prop :=
  ∀ j : ℤ, (F[false,f₀,j] : ℝ → H[j,false] × H[j,false]) =ᵐ[τ] F[false,g₀,j] ∧
    (F[true,f₁,j] : ℝ → H[j,true] × H[j,true]) =ᵐ[τ] F[true,g₁,j]

/-- At each band, both the continuous pivot and the energy part of each weak derivative
are exactly the restrictions of their full-interval values. -/
def CIRJetEnergyPast (n : ℕ) (u : cirPairedEnergyJet hν hr hT n)
    (v : cirPairedEnergyJet hν hr ht n) : Prop :=
  ∀ j : ℤ, (∀ i : Fin ((n+1)+1), C[ht,false,n+1,i,j,v.val.1] =
      timeContinuousImageGraphInitialRestriction ht htT A[j,false] C[hT,false,n+1,i,j,u.val.1]) ∧
    (∀ i : Fin (n+1), C[ht,true,n,i,j,v.val.2] =
      timeContinuousImageGraphInitialRestriction ht htT A[j,true] C[hT,true,n,i,j,u.val.2])

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The order-zero past agreement propagates to all orders of the physical solution operator. -/
theorem cirJetLinearSolution_past (n : ℕ)
    (P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
    (Q : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t)
    (hc : ∀ j : ℤ, CIRPhysicalJetCausal hν hr j htT (P j) (Q j))
    {B₀ B₁ B : ℝ}
    (R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁)
    (U : ∀ j, CIRPhysicalJetResolution hν hr (Q j) B₀ B₁)
    (f₀ : X → K[T,false]) (g₀ : Y → K[t,false]) (f₁ : X → K[T,true]) (g₁ : Y → K[t,true])
    (hf : CIRPhysicalJetSources hν hr n f₀ f₁) (hg : CIRPhysicalJetSources hν hr n g₀ g₁)
    (hb : CIRPhysicalJetMapBound hν hr n (P := P) R f₁ B)
    (S : cirJetLinearOperator hν hr hT n X) (V : cirJetLinearOperator hν hr ht n Y)
    (hs : IsCIRJetLinearSolution hν hr hT n (cirJetSolvedLight hν hr (P := P) R f₁)
      (cirJetSolvedHeavy hν hr (P := P) R f₁) B S)
    (hv : IsCIRJetLinearSolution hν hr ht n (cirJetSolvedLight hν hr (P := Q) U g₁)
      (cirJetSolvedHeavy hν hr (P := Q) U g₁) B V)
    (x : X) (y : Y) (hp : CIRJetFluxPast hν hr (f₀ x) (g₀ y) (f₁ x) (g₁ y)) :
    CIRJetEnergyPast hν hr ht htT hT n (cirJetLinearOperatorApply hν hr hT n S x)
      (cirJetLinearOperatorApply hν hr ht n V y) := by
  intro j
  have he := hc j (R j) (U j) _ _ _ _ (hf.1 x j) (hg.1 y j) (hp j).1 (hp j).2
  let u := cirJetLinearOperatorApply hν hr hT n S x
  let v := cirJetLinearOperatorApply hν hr ht n V y
  refine ⟨?_,?_⟩
  · exact cirWeakEnergyJet_restrict_of_orbits hν hr ht htT hT false (n+1) j u.val.1 v.val.1
      (U[R,f₁ x,j]).1 (U[U,g₁ y,j]).1 (hb j x).1.1 he.1 (fun i => (hs.2 x).1 i j) (fun i => (hv.2 y).1 i j)
  · exact cirWeakEnergyJet_restrict_of_orbits hν hr ht htT hT true n j u.val.2 v.val.2
      (U[R,f₁ x,j]).2 (U[U,g₁ y,j]).2 (hb j x).2.1 he.2 (fun i => (hs.2 x).2 i j) (fun i => (hv.2 y).2 i j)

end DufetelleMath.MathematicalFinance
