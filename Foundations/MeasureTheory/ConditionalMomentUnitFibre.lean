/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.CompletedFibreCondExp

/-! A conditional expectation on a product density with normalized fibres. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MeasureTheory

open LSV.Calibration

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- When the weighted fibre has mass one, the conditional moment is the
unnormalized fibre integral itself. -/
theorem condExp_weightedProduct_of_unitFibre (p V : X × Y → ℝ)
    (hpMeas : Measurable p) (hVMeas : Measurable V) (hp : Integrable p (μ.prod ν))
    (hNonneg : ∀ z, 0 ≤ p z) (hVpos : ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → 0 < V z)
    (hVp : Integrable (fun z => V z*p z) (μ.prod ν)) (hden : ∀ᵐ x ∂μ, ∫ y, p (x,y) ∂ν = 1) :
    let ρ := (μ.prod ν).withDensity (fun z => ENNReal.ofReal (p z))
    ρ.map Prod.fst = μ →
    (fun z : X × Y => ∫ y, V (z.1,y)*p (z.1,y) ∂ν) =ᵐ[ρ]
      ρ[V | MeasurableSpace.comap (Prod.fst : X × Y → X) inferInstance] := by
  intro ρ hMap
  let M := completedConditionalMoment (ν := ν) p V
  have hM : M =ᵐ[μ] fun x => ∫ y, V (x,y)*p (x,y) ∂ν := by
    filter_upwards [hden,completedConditionalMoment_weighted_marginal_of_pos_on_support
      p V hpMeas hVMeas hp hNonneg hVpos hVp] with x hx hMx
    change M x*(∫ y, p (x,y) ∂ν) = _ at hMx
    simpa only [hx,mul_one] using hMx
  have hMP : MeasurePreserving (Prod.fst : X × Y → X) ρ μ := ⟨measurable_fst,hMap⟩
  have hLift : (fun z : X × Y => M z.1) =ᵐ[ρ] fun z => ∫ y, V (z.1,y)*p (z.1,y) ∂ν :=
    hMP.quasiMeasurePreserving.ae hM
  exact hLift.symm.trans
    (completedConditionalMoment_condExp_of_pos_on_support p V hpMeas hVMeas hp hNonneg hVpos hVp)

end DufetelleMath.MeasureTheory
