/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Agreement at order zero determines every shared physical price derivative. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)

include hν hr in
/-- Restricting the heavy price orbit to the light pivot identifies the derivatives
of any two representatives agreeing at order zero. -/
theorem cirFluxHasWeakPriceDerivative_agree_weights (j : ℝ)
    {f u : P[j,false]} {g v : P[j,true]}
    (hf : cirFluxHasWeakPriceDerivative j false f u)
    (hg : cirFluxHasWeakPriceDerivative j true g v) (ha : f =ᵐ[μ[j,false]] g) :
    u =ᵐ[μ[j,false]] v := by
  let _ : IsFiniteMeasure μ[j,false] := cirEnergyMeasure_finite ν₀ hr j false
  let _ : IsFiniteMeasure μ[j,true] := cirEnergyMeasure_finite ν₀ hr j true
  let A := cirProductPivotRestrictHeavy hν hr j
  have hac : μ[j,false] ≪ μ[j,true] := Measure.absolutelyContinuous_of_le (by
    rw [cirLightEnergyMeasure_eq_prod]
    exact cirLightMeasure_le hν hr j true)
  have he : (fun d => cirPriceShiftLp ν₀ hr j d false f) =
      fun d => A (cirPriceShiftLp ν₀ hr j d true g) := by
    funext d
    apply Lp.ext
    have q := quasiMeasurePreserving_cirPriceShift ν₀ hr j d false
    exact ((cirPriceShiftLp_ae ν₀ hr j d false f).trans (q.ae_eq_comp ha)).trans
      ((cirProductPivotRestrictHeavy_ae hν hr j _).trans
        (hac.ae_eq (cirPriceShiftLp_ae ν₀ hr j d true g))).symm
  have h₀ := hasDerivAt_cirFluxPriceOrbit_of_weakDerivative hν hr j false f u hf
  have h₁ := hasDerivAt_cirFluxPriceOrbit_of_weakDerivative hν hr j true g v hg
  rw [he] at h₀
  have hv : u = A v := h₀.unique (A.hasFDerivAt.comp_hasDerivAt 0 h₁)
  rw [hv]
  exact cirProductPivotRestrictHeavy_ae hν hr j v

variable {τ : Measure ℝ}
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),w] 2 τ)

include hν hr in
/-- Two separately bounded pivot jets with the same order-zero profile agree
through the full shared order at every center. -/
theorem IsCIRTwoWeightPivotJet.of_zero_agreement {n : ℕ} {B₀ B₁ : ℝ}
    {f : Y[false]} {g : Y[true]}
    (hf : IsCIRPivotJet (τ := τ) ν rate false f (n+1) B₀)
    (hg : IsCIRPivotJet (τ := τ) ν rate true g n B₁)
    (ha : ∀ i : ℤ, ∀ᵐ t ∂τ, f i 0 t =ᵐ[μ[(i : ℝ),false]] g i 0 t) :
    IsCIRTwoWeightPivotJet f g n B₀ B₁ := by
  refine ⟨hf, hg, ?_⟩
  intro i d hd
  filter_upwards [hf.tests i, hg.tests i, ha i] with t ht ht' he
  induction d with
  | zero => exact he
  | succ k ih =>
    have hk : k < n := hd
    exact cirFluxHasWeakPriceDerivative_agree_weights hν hr (i : ℝ)
      (ht k (Nat.lt_succ_of_lt hk)) (ht' k hk) (ih hk.le)

end DufetelleMath.MathematicalFinance
