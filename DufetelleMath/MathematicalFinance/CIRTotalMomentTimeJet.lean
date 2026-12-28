/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMomentTimeJet
import DufetelleMath.MathematicalFinance.CIRMarkedFactorAssembly

/-! The reference plus the state increment in the order-s time-energy space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformEnergyMapGraphGroup cirUniformEnergyMapGraphSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (heavy : Bool)
  [localFinite : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "S[" j "]" => @cirClosedEnergyGraph_component ν rate μ[j] (localFinite j) 0
local notation "G[" j "]" => timeContinuousImageGraph hT.le S[j]
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)
local notation "W[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos

local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "R[" t "]" =>
  max 1 (Real.sqrt t) * Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ)

/-- Adding the equilibrium keeps compatibility at order zero. The bound
depends on the initial horizon and is uniform in each shorter interval. -/
theorem exists_cirTotalMomentTimeJet (s : ℕ) (hle : T ≤ T₀)
    (u : ∀ j : ℤ, Fin (s+1) → G[j]) {B : ℝ}
    (hNorm : ∀ j k, ‖u j k‖ ≤ B)
    (hWeak : ∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2)
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) :
    ∃ v : ∀ j : ℤ, Fin (s+1) → G[j],
      (∀ j k, ‖v j k‖ ≤ R[T₀]+B) ∧
      (∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
        (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (v j i.succ).val.2 =
          (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (v j i.castSucc).val.2) ∧
      (∀ (j k : ℤ) (t : Θ),
        cirEnergyPivot_changeCenter ν₀ hr heavy j k ((v j 0).val.1 t) = (v k 0).val.1 t) ∧
      ∀ (j : ℤ) (t : Θ), ∀ᵐ z ∂μ[j], (v j 0).val.1 t z = 1 + (u j 0).val.1 t z := by
  refine (exists_cirConstantMomentTimeJet_le hν hr hT heavy s hle).elim fun a ha =>
    ⟨fun j i => a j i + u j i,fun j i => (norm_add_le _ _).trans (add_le_add (ha.1 j i) (hNorm j i)),
      ?_,?_,?_⟩
  · intro j i test
    let P := (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ
    let D := (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ
    exact (map_add P (a j i.succ).val.2 (u j i.succ).val.2).trans
      ((congrArg₂ (· + ·) (ha.2.1 j i test) (hWeak j i test)).trans
        (map_add D (a j i.castSucc).val.2 (u j i.castSucc).val.2).symm)
  · intro j k t
    let A := cirEnergyPivot_changeCenter ν₀ hr heavy j k
    exact (map_add A ((a j 0).val.1 t) ((u j 0).val.1 t)).trans
      (congrArg₂ (· + ·) (ha.2.2.1 j k t) (hPivot j k t))
  · intro j t
    have hc := Lp.coeFn_add ((a j 0).val.1 t) ((u j 0).val.1 t)
    refine (hc.and (ha.2.2.2 j t)).mono fun z hz => ?_
    exact hz.1.trans (congrArg (· + (u j 0).val.1 t z) hz.2)

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)] in
include hν hr in
/-- Equality in either pivot implies agreement under the original gamma
law for almost every price. -/
theorem cirEnergyPivot_ae_gamma_of_ae (j : ℤ) {f g : State → ℝ} (he : f =ᵐ[μ[j]] g) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ y ∂γ, f (x,y) = g (x,y) := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hac : volume ≪ volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j) :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j z)).ne')
  exact hac.ae_le (Measure.ae_ae_of_ae_prod
    ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j : ℝ) heavy)).ae_eq he))

end DufetelleMath.MathematicalFinance
