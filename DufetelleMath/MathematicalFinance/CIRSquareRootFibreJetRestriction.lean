/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibreRestriction
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootFibre

/-! A common square-root fibre at all shared orders of a pair of physical energy jets. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" w "," n "]" => cirWeakEnergyJet hν hr hT w n
local notation "Z[" w "," n "," k "," i "]" => cirEnergyJetCoord hν hr hT w n k i
local notation "J[" w "]" => cirWeakEnergyJetSquareRootFibre hν hr hT w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

private theorem restrictByFibreObservations {H K : Type} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {μ : Measure ℝ} {x u : Lp H 2 μ} {y v : Lp K 2 μ} (r : H → K)
    (hx : x = u) (hy : y = v) (huv : r ∘ u =ᵐ[volume] v) : r ∘ x =ᵐ[volume] y := by
  subst x y
  exact huv

/-- On the common energy orders, restriction of physical states implies restriction of
the full square-root fibre, including its extra horizontal derivative. -/
theorem cirWeakEnergyJetSquareRootFibre_restrictHeavy_of_eq_ae
    (n : ℕ) (u : Y[false,n+1]) (v : Y[true,n]) (i : ℤ)
    (hu : ∀ k : Fin (n+1), Z[false,n+1,k.castSucc,i] u =
      cirTimeEnergy_restrictHeavy hν hr (i : ℝ) hT (Z[true,n,k,i] v)) :
    ∀ᵐ t ∂τ, ∀ d : Fin (n+2), R ∘ J[true] n v i d t =ᵐ[volume] J[false] (n+1) u i d.castSucc t := by
  have he (k : Fin (n+1)) := cirTimeEnergy_squareRootFibre_restrictHeavy_ae hν hr (i : ℝ) hT
    (Z[false,n+1,k.castSucc,i] u) (Z[true,n,k,i] v) (hu k)
  have hl := cirWeakEnergyJetSquareRootFibre_ae hν hr hT false (n+1) u
  have hh := cirWeakEnergyJetSquareRootFibre_ae hν hr hT true n v
  refine (hh.and (hl.and (ae_all_iff.2 he))).mono ?_
  intro t ht d
  have hv := ht.1 i
  have hx := ht.2.1 i
  have hy := ht.2.2
  refine Fin.lastCases (motive := fun e => R ∘ J[true] n v i e t =ᵐ[volume]
    J[false] (n+1) u i e.castSucc t) ?_ ?_ d
  · exact restrictByFibreObservations R (hv (Fin.last n)).2 (hx (Fin.last n).castSucc).2
      (hy (Fin.last n)).2
  · exact fun k => restrictByFibreObservations R (hv k).1 (hx k.castSucc).1 (hy k).1

end DufetelleMath.MathematicalFinance
