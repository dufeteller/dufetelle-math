/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentOperator
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentWeakTests

/-! Weak price tests for the original-gamma moments with variable time profiles. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirVariableMomentTimeTestGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableMomentTimeTestSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "M" => cirVariableGammaMomentTime (T := T) hν hr j heavy

/-- Pairing with two gamma-almost-everywhere equal profiles gives the same
spatial moment for any closed energy state. -/
theorem cirClosedEnergyFactorMoment_congr_profile {a b : ℝ → ℝ}
    (ha : MemLp a 2 γ) (hb : MemLp b 2 γ) (he : a =ᵐ[γ] b) (i : Fin 3) (u : V) :
    cirClosedEnergyFactorMoment hν hr j heavy ha i u = cirClosedEnergyFactorMoment hν hr j heavy hb i u := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let S := cirClosedEnergyGraph_component ν rate μ i
  have hh : (fun x => ∫ y, a y*S u (x,y) ∂γ) =ᵐ[w] fun x => ∫ y, b y*S u (x,y) ∂γ :=
    ae_of_all w fun x => integral_congr_ae (he.mono fun y hy => congrArg (·*S u (x,y)) hy)
  exact Lp.ext ((cirClosedEnergyFactorMoment_ae hν hr j heavy ha i u).trans
    (hh.trans (cirClosedEnergyFactorMoment_ae hν hr j heavy hb i u).symm))

/-- In an almost-everywhere smooth original-gamma profile field, the
Bochner weak price derivative commutes with the moment. The profile
need only have the specified smooth representative at almost every date. -/
theorem cirVariableGammaMomentTime_weakTests_ae (a : Lp A ⊤ τ) (u v : Lp V 2 τ)
    (hWeak : ∀ test : cirInteriorTests,
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ v =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ u)
    (hSmooth : ∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ a t =ᵐ[γ] ψ) :
    ∀ᵐ t ∂τ, ∀ φ : ScalarPriceTest,
      (∫ x, M 0 a v t x*φ.val x) = -(∫ x, M 0 a u t x*deriv φ.val x) := by
  filter_upwards [cirBochnerPriceWeakTests_joint_ae hν hr j heavy u v hWeak,hSmooth,
    cirVariableGammaMomentTime_ae hν hr j heavy 0 a v,
    cirVariableGammaMomentTime_ae hν hr j heavy 0 a u] with t ht hs hv hu
  obtain ⟨ψ,hψS,hψRep⟩ := hs
  have hψ : MemLp ψ 2 γ := (memLp_congr_ae hψRep).mp (Lp.memLp (a t))
  intro φ
  rw [hv,hu,cirClosedEnergyFactorMoment_congr_profile hν hr j heavy (Lp.memLp (a t)) hψ hψRep 0 (v t),
    cirClosedEnergyFactorMoment_congr_profile hν hr j heavy (Lp.memLp (a t)) hψ hψRep 0 (u t)]
  exact cirSpatialFactorMoment_weakTest hν hr j heavy hψS hψ (u t) (v t) ht φ

/-- At the highest price order the matched horizontal energy profile
supplies a weak derivative for a variable-time moment of the state. -/
theorem cirVariableGammaMomentTime_horizontal_weakTests_ae (a b : Lp A ⊤ τ) (u : Lp V 2 τ)
    (hSmooth : ∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ a t =ᵐ[γ] ψ)
    (hMatch : ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, b t y*Real.sqrt (rate*y/ν) = a t y) :
    ∀ᵐ t ∂τ, ∀ φ : ScalarPriceTest,
      (∫ x, M 1 b u t x*φ.val x) = -(∫ x, M 0 a u t x*deriv φ.val x) := by
  filter_upwards [hSmooth,hMatch,cirVariableGammaMomentTime_ae hν hr j heavy 1 b u,
    cirVariableGammaMomentTime_ae hν hr j heavy 0 a u] with t hs hm hv hu
  obtain ⟨ψ,hψS,hψRep⟩ := hs
  have hψ : MemLp ψ 2 γ := (memLp_congr_ae hψRep).mp (Lp.memLp (a t))
  have hm' : (fun y => b t y*Real.sqrt (rate*y/ν)) =ᵐ[γ] (a t : ℝ → ℝ) := hm
  have he : (fun y => b t y*Real.sqrt (rate*y/ν)) =ᵐ[γ] ψ := hm'.trans hψRep
  intro φ
  rw [hv,hu,cirClosedEnergyFactorMoment_congr_profile hν hr j heavy (Lp.memLp (a t)) hψ hψRep 0 (u t)]
  exact cirClosedEnergyFactorPairing_price_weak hν hr j heavy (u t) hψS hψ (Lp.memLp (b t))
    he φ.prop.1 φ.prop.2

end DufetelleMath.MathematicalFinance
