/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRTimeGraphInitialPriceOrbit
import Foundations.Analysis.TimeContinuousImageGraphInitialInterval

/-! Initial restrictions of the weak price coordinates, including the continuous pivot trace. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirCenterPriceEnergyJetGroup cirCenterPriceEnergyJetSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ht : 0 ≤ t) (htT : t ≤ T) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "S[" j "]" => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) heavy) 0
local notation "G[" s "," j "]" => cirJetZeroGraph (T := s) (ν := ν) (rate := rate) heavy j
local notation "E[" hs "," j "]" => cirJetTrace (ν := ν) (rate := rate) hs heavy j
local notation "O[" j "," x "]" => cirJetOrbit hν hr heavy j x
local notation "X[" hs "," n "]" => cirWeakEnergyJet hν hr hs heavy n

/-- All weak price coordinates restrict in both the energy space and the continuous pivot
as soon as their generating order-zero solutions agree on the initial interval. -/
theorem cirWeakEnergyJet_restrict_of_orbits (n : ℕ) (j : ℤ)
    (u : X[hT,n]) (v : X[ht,n]) (g : G[T,j]) (w : G[t,j])
    (h : ContDiff ℝ n O[j,g])
    (hw : zeroTraceInitialIntervalRestriction htT (hilbertPivotMass S[j]) g = w)
    (hu : ∀ i : Fin (n+1), cirEnergyJetCoord hν hr (hT) heavy n i j u =
      E[hT,j] (iteratedDeriv i.val O[j,g] 0))
    (hv : ∀ i : Fin (n+1), cirEnergyJetCoord hν hr ht heavy n i j v =
      E[ht,j] (iteratedDeriv i.val O[j,w] 0)) (i : Fin (n+1)) :
    cirEnergyJetCoord hν hr ht heavy n i j v =
      timeContinuousImageGraphInitialRestriction ht htT S[j]
        (cirEnergyJetCoord hν hr (hT) heavy n i j u) := by
  subst w
  have he := (cirZeroTracePriceShift_iteratedDeriv_initialIntervalRestriction hν hr j heavy htT n g h).2
    i.val (Nat.le_of_lt_succ i.isLt)
  exact (hv i).trans ((congrArg E[ht,j] he.1).trans
    ((zeroTraceTimeEnergyEmbedding_initialIntervalRestriction ht htT S[j] _).trans
      (congrArg (timeContinuousImageGraphInitialRestriction ht htT S[j]) (hu i).symm)))

end DufetelleMath.MathematicalFinance
