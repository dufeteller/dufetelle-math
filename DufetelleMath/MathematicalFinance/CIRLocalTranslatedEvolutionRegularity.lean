/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad
import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative
import Foundations.Analysis.SmoothClassEvolutionTransport

/-! Higher price regularity of the local physical CIR evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalHigherGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalHigherGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "Pu" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

/-- The actual local physical solution has the price smoothness of its
bounded coefficient and normalized flux paths in the full time graph. -/
theorem contDiff_cirLocalPhysicalEvolutionOrbit (a D c L σ q : W) (f : F) (g : G) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hFlux : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d f))
    (hInv : (zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q 0)).IsInvertible)
    (hg : zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q 0) g =
      cirBochnerTranslatedFluxLoad hν hr j heavy L σ f 0) :
    ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j heavy d g) := by
  let _ : CompleteSpace (cirClosedEnergyGraph ν rate μe) := cirClosedEnergyGraph_completeSpace ν rate μe
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q
  let F₀ := cirBochnerTranslatedFluxLoad hν hr j heavy L σ f
  have hA := contDiff_cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q n hCoeff
  have hF := contDiff_cirBochnerTranslatedFluxLoad hν hr j heavy L σ f n (hCoeff L (by simp))
    (hCoeff σ (by simp)) hFlux
  have he (d : ℝ) : (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g) = F₀ d := by
    change (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g) = F₀ d
    rw [show zeroTraceEvolutionOfClass J (A 0) g = F₀ 0 from hg]
    exact (cirBochnerTranslatedFluxLoad_intertwines hν hr j heavy L σ f d).symm
  have hData : ContDiff ℝ n (fun d => (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g)) := by
    rwa [funext he]
  exact (contDiff_classEvolutionOrbit J Pu Q (fun d => hilbertPivotMass_comp_cirPriceShift hν hr j d heavy)
    (cirClosedEnergyGraph_priceShift_add hν hr j heavy) (cirClosedEnergyGraph_priceShiftDual_add hν hr j heavy)
    A g n hA (cirBochnerTranslatedSpatialForm_intertwines hν hr ξ j heavy false a D c L σ q) hInv hData).1

/-- The iterated price derivatives of the local full time graph obey the
usual physical distributional equations in the price coordinate. -/
theorem cirLocalPhysicalEvolutionOrbit_iterated_weakTests (g : G) {n : ℕ}
    (h : ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j heavy d g)) :
    let u (k : ℕ) := iteratedDeriv k (fun d => cirZeroTracePriceShift hν hr j heavy d g) 0
    ∀ k < n, ∀ φ : cirInteriorTests,
      (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ (u (k+1)).val.1 =
        (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ (u k).val.1 := by
  intro u k hk
  let S := cirZeroTracePriceShift (T := T) hν hr j heavy
  have hm : ContDiff ℝ (k+1 : ℕ) (fun d => S d g) := h.of_le
    (by exact_mod_cast Nat.succ_le_of_lt hk)
  have he := hasDerivAt_iteratedDeriv_translationOrbit S (cirZeroTracePriceShift_add hν hr j heavy) g k hm
  exact cirZeroTracePriceDerivative_weakTests hν hr j heavy (u k) (u (k+1)) he

end

end DufetelleMath.MathematicalFinance
