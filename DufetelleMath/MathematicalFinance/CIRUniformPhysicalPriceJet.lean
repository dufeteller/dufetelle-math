/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeEnergyCenterPriceJets
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetAssembly
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Uniform assembly of actual compatible CIR price orbits in the weak time-energy jet. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirCenterPriceEnergyJetGroup cirCenterPriceEnergyJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "S[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "J[" j "]" => hilbertPivotMass S[j]
local notation "τ" => volume.restrict (Ioc 0 T)

noncomputable abbrev cirJetZeroGraph (j : ℤ) : Type :=
  ↥(zeroTraceTimeGraph (μ := τ) J[j] 0)

local notation "G[" j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) heavy j

noncomputable abbrev cirJetOrbit (j : ℤ) (x : G[j]) : ℝ → G[j] :=
  fun d => cirZeroTracePriceShift hν hr (j : ℝ) heavy d x

noncomputable abbrev cirJetTrace (j : ℤ) (x : G[j]) :
    cirEnergyJetGraph (ν := ν) (rate := rate) hT heavy j :=
  zeroTraceTimeEnergyEmbedding hT S[j] x

local notation "E[" j "]" => cirJetTrace (ν := ν) (rate := rate) hT heavy j
local notation "O[" j "," x "]" => cirJetOrbit hν hr heavy j x
local notation "X[" n "]" => cirWeakEnergyJet hν hr hT heavy n

private theorem compatible_physical_priceJet (i : ℕ) (j k : ℤ) (x : G[j]) (y : G[k])
    (hx : ContDiff ℝ i O[j,x]) (hy : ContDiff ℝ i O[k,y])
    (hxy : cirZeroTraceTimeGraph_changeCenter hν hr j k heavy x = y) :
    cirTimeEnergy_changeCenter ν₀ hr hT heavy j k (E[j] (iteratedDeriv i O[j,x] 0)) =
      E[k] (iteratedDeriv i O[k,y] 0) := by
  let z := cirZeroTraceTimeGraph_changeCenter hν hr j k heavy x
  have hz : ContDiff ℝ i O[k,z] :=
    Eq.mpr (congrArg (fun u : G[k] => ContDiff ℝ i O[k,u]) hxy) hy
  have h := cirTimeEnergy_changeCenter_priceJet hν hr hT j k heavy x hx hz
  exact h.trans (congrArg (fun u : G[k] => E[k] (iteratedDeriv i O[k,u] 0)) hxy)

/-- Compatible physical orbits and a common graph budget give a point of
 the complete uniformly localized weak price-jet space. -/
theorem exists_cirUniformPhysicalPriceJet_of_orbits (n : ℕ) (g : ∀ j : ℤ, G[j])
    (hSmooth : ∀ j : ℤ, ContDiff ℝ n O[j,(g j)])
    (hCenter : ∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k heavy (g j) = g k)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ (j : ℤ) (i : Fin (n+1)), ‖iteratedDeriv i.1 O[j,(g j)] 0‖ ≤ B) :
    ∃ U : X[n], cirEnergyJetNorm hν hr hT heavy n U ≤ Real.sqrt 2*B ∧
      ∀ (i : Fin (n+1)) (j : ℤ), cirEnergyJetCoord hν hr hT heavy n i j U =
        E[j] (iteratedDeriv i.1 O[j,(g j)] 0) := by
  let raw (i : Fin (n+1)) (j : ℤ) := iteratedDeriv i.1 O[j,(g j)] 0
  let localEnergy (i : Fin (n+1)) (j : ℤ) := E[j] (raw i j)
  have he (i : Fin (n+1)) (j k : ℤ) :
      cirTimeEnergy_changeCenter ν₀ hr hT heavy j k (localEnergy i j) = localEnergy i k := by
    have hi : (i.1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hl : ContDiff ℝ i.1 O[j,(g j)] := (hSmooth j).of_le hi
    have hk : ContDiff ℝ i.1 O[k,(g k)] := (hSmooth k).of_le hi
    exact compatible_physical_priceJet hν hr hT heavy i.1 j k (g j) (g k) hl hk (hCenter j k)
  have hNorm (i : Fin (n+1)) (j : ℤ) : ‖localEnergy i j‖ ≤ Real.sqrt 2*B :=
    (norm_zeroTraceTimeEnergyEmbedding_apply_le hT S[j] (raw i j)).trans
      (mul_le_mul_of_nonneg_left (hBound j i) (Real.sqrt_nonneg _))
  have hBudget : 0 ≤ Real.sqrt 2*B := mul_nonneg (Real.sqrt_nonneg _) hB
  have hWeak (i : Fin n) (j : ℤ) (φ : cirInteriorTests) :
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ (localEnergy i.succ j).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ (localEnergy i.castSucc j).val.2 :=
    cirLocalPhysicalEvolutionOrbit_iterated_weakTests hν hr (j : ℝ) heavy (g j) (hSmooth j) i.1 i.isLt φ
  exact exists_cirUniformTimeEnergyPriceSpace_of_local_tests hν hr hT heavy n localEnergy hBudget hNorm he hWeak

end DufetelleMath.MathematicalFinance
