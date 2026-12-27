/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse
import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero

/-! Lift a compact scalar price path to the physical CIR product measure. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T

include hν hr in
private theorem cirLightEnergyMeasure_fst_preserving : MeasurePreserving Prod.fst μe w := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  rw [cirLightEnergyMeasure_eq_prod]
  exact measurePreserving_fst

/-- Lifting a bounded price coefficient to the light product pivot is isometric. -/
noncomputable def cirLightPriceCoefficientLift : B₀ →ₗᵢ[ℝ] B :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (cirLightEnergyMeasure_fst_preserving hν hr j)

/-- The lifted coefficient is the original price field almost everywhere. -/
theorem cirLightPriceCoefficientLift_ae (b : B₀) :
    cirLightPriceCoefficientLift hν hr j b =ᵐ[μe] fun z => b z.1 :=
  Lp.coeFn_compMeasurePreserving b (cirLightEnergyMeasure_fst_preserving hν hr j)

/-- A compact continuous scalar time path yields a bounded physical
Bochner class and retains its factor-constant interpretation. -/
noncomputable def cirLightBochnerPriceCoefficient (hT : 0 ≤ T) (b : C(Θ,B₀)) : Lp B ⊤ τ :=
  boundedBochnerTimePath hT ⟨fun t => cirLightPriceCoefficientLift hν hr j (b t),
    (cirLightPriceCoefficientLift hν hr j).continuous.comp b.continuous⟩

/-- The light Bochner coefficient is the price path lifted at almost every date. -/
theorem cirLightBochnerPriceCoefficient_ae (hT : 0 ≤ T) (b : C(Θ,B₀)) :
    ∀ᵐ t ∂τ, cirLightBochnerPriceCoefficient hν hr j hT b t =ᵐ[μe] fun z => b (projIcc 0 T hT t) z.1 := by
  have h := boundedBochnerTimePath_ae hT
    (⟨fun t => cirLightPriceCoefficientLift hν hr j (b t),
      (cirLightPriceCoefficientLift hν hr j).continuous.comp b.continuous⟩ : C(Θ,B))
  filter_upwards [h] with t ht
  change cirLightBochnerPriceCoefficient hν hr j hT b t = _ at ht
  rw [ht]
  exact cirLightPriceCoefficientLift_ae hν hr j _

/-- Collect the principal, drift, score and reaction coefficients into
one continuous scalar price form path. -/
noncomputable def cirCollectedScalarPricePath (a b L q : C(Θ,B₀)) : C(Θ,B₀ × B₀ × B₀ × B₀) := by
  let A (t : Θ) := (1/2 : ℝ) • a t
  have hA : Continuous A := by
    change Continuous (fun t => (1/2 : ℝ) • a t)
    exact (continuous_const (y := (1/2 : ℝ))).smul a.continuous
  let M : B₀ →L[ℝ] B₀ →L[ℝ] B₀ := bochnerScalarMul
  have hL : Continuous (fun t => M (L t)) := M.continuous.comp L.continuous
  exact ⟨fun t => (A t,b t,M (L t) (A t),M (L t) (b t)+q t),
    hA.prodMk (b.continuous.prodMk ((hL.clm_apply hA).prodMk ((hL.clm_apply b.continuous).add q.continuous)))⟩

end DufetelleMath.MathematicalFinance
