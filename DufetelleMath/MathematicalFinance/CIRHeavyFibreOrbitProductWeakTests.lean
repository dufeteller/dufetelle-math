/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakVectorPriceJetProductTests
import DufetelleMath.MathematicalFinance.CIRHeavyPriceOrbitFibreBand

/-! Physical weak product tests for the square-root-factor trace of heavy CIR state orbits. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance heavyProductGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance heavyProductGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "w" => cirPriceBandWeight j
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "γ₀" => (gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
local notation "H" => (Lp ℝ 2 γ₀ : Type)
local notation "R" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ₁ 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => (zeroTraceTimeGraph («μ» := τ) J 0 : Type)
local notation "F" => cirHeavyPivotSqrtFibreObservation hν hr j

/-- Weak derivatives of the scalar multiplier and the heavy price orbit combine by Leibniz
in the unweighted-factor square-root trace, at each time and under each Hilbert test. -/
theorem cirHeavyFibreOrbitProduct_weakTest {n k : ℕ} (hk : k < n)
    (u : ℕ → R) (g : ℕ → G) (t : Θ) (a : H)
    (hDu : ∀ d < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) x*φ x) = -(∫ x, u d x*deriv φ x))
    (hDg : ∀ d < n, HasDerivAt (fun h => cirZeroTracePriceShift hν hr j true h (g d)) (g (d+1)) 0)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    let v (d : ℕ) (x : ℝ) := F (zeroTracePivotTrace hT.le S (g d) t) x
    (∫ x, ⟪a,vectorPriceJetProduct (fun d y => u d y) v (k+1) x⟫_ℝ*φ x) =
      -(∫ x, ⟪a,vectorPriceJetProduct (fun d y => u d y) v k x⟫_ℝ*deriv φ x) := by
  intro v
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  let L : H →L[ℝ] ℝ := innerSL ℝ a
  have hu (d : ℕ) (_hd : d ≤ n) : LocallyIntegrable (u d) volume :=
    locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp (u d))
  have hv (d : ℕ) (_hd : d ≤ n) : LocallyIntegrable (fun x => L (v d x)) volume := by
    let b := F (zeroTracePivotTrace hT.le S (g d) t)
    let c := L.compLpL 2 μ b
    have hc : LocallyIntegrable c volume := locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp c)
    exact hc.congr (hAC.ae_eq (L.coeFn_compLpL b))
  exact vectorPriceJetProduct_weakTest hk L (fun d x => u d x) v hu hv hDu
    (fun d hd ψ hψ hψC => cirHeavyPriceOrbit_sqrtFibre_weakTest hν hr j hT (g d) (g (d+1))
      (hDg d hd) a t ψ hψ hψC) φ hφ hφC

end DufetelleMath.MathematicalFinance
