/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredTranslatedClasses
import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative
import Foundations.Analysis.SmoothClassEvolutionTransport

/-! Strong and weak higher price regularity of the centered physical evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredHigherGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredHigherGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy
local notation "Qc" => cirCenteredGraph_priceShiftDual hν hr j heavy
local notation "Jc" => cirCenteredGraphMass hν hr j heavy
local notation "G" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)

/-- The actual centered physical solution has as many price derivatives in
the zero-trace time graph as its translated coefficient and flux paths. -/
theorem contDiff_cirCenteredPhysicalEvolutionOrbit (a D c L σ q : W) (f : F) (g : G) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hFlux : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d f))
    (hInv : (zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q 0)).IsInvertible)
    (hg : zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q 0) g =
      cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f 0) :
    ContDiff ℝ n (fun d => cirCenteredZeroTracePriceShift hν hr j heavy d g) := by
  let A := cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q
  let F₀ := cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f
  have hA := contDiff_cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q n hCoeff
  have hF := contDiff_cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f n (hCoeff L (by simp))
    (hCoeff σ (by simp)) hFlux
  have hg₀ : zeroTraceEvolutionOfClass Jc (A 0) g = F₀ 0 := hg
  have he (d : ℝ) : (Qc d).compLpL 2 τ (zeroTraceEvolutionOfClass Jc (A 0) g) = F₀ d := by
    have hF₀ : F₀ d = (Qc d).compLpL 2 τ (F₀ 0) := cirCenteredTranslatedBochnerLoad_intertwines hν hr j heavy L σ f d
    exact (congrArg ((Qc d).compLpL 2 τ) hg₀).trans hF₀.symm
  have hData : ContDiff ℝ n (fun d => (Qc d).compLpL 2 τ (zeroTraceEvolutionOfClass Jc (A 0) g)) :=
    (funext he).symm ▸ hF
  exact (contDiff_classEvolutionOrbit Jc Pc Qc (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy)
    (cirCenteredGraph_priceShift_add hν hr j heavy) (cirCenteredGraph_priceShiftDual_add hν hr j heavy)
    A g n hA (cirCenteredTranslatedBochnerForm_intertwines hν hr ξ j heavy a D c L σ q) hInv hData).1

/-- Each successive graph derivative of a sufficiently smooth orbit gives
the physical weak price derivative of the preceding graph state. -/
theorem cirCenteredPhysicalEvolutionOrbit_iterated_weakTests (g : G) {n : ℕ}
    (h : ContDiff ℝ n (fun d => cirCenteredZeroTracePriceShift hν hr j heavy d g)) :
    let I := (cirCenteredGraphSubmodule hν hr j heavy).subtypeL
    let u (k : ℕ) := iteratedDeriv k (fun d => cirCenteredZeroTracePriceShift hν hr j heavy d g) 0
    ∀ k < n, ∀ φ : cirInteriorTests,
      ((cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ (u (k+1)).val.1 =
        ((cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ (u k).val.1 := by
  intro I u k hk
  let S := cirCenteredZeroTracePriceShift (T := T) hν hr j heavy
  have hm : ContDiff ℝ (k+1 : ℕ) (fun d => S d g) := h.of_le
    (by exact_mod_cast Nat.succ_le_of_lt hk)
  have he := hasDerivAt_iteratedDeriv_translationOrbit S (cirCenteredZeroTracePriceShift_add hν hr j heavy) g k hm
  exact cirCenteredZeroTracePriceDerivative_weakTests hν hr j heavy (u k) (u (k+1)) he

end

end DufetelleMath.MathematicalFinance
