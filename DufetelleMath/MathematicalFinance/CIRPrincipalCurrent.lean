/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentObservation

/-! Order-zero observations of the coefficients multiplying horizontal derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

section Spatial

variable {ν rate : ℝ} (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- This pair is multiplied by the price derivative of the joint perturbation. -/
def IsCIRPrincipalCurrent (a : ℝ) (c w p : ℝ → ℝ) (u : V) (f : H × H) : Prop :=
  ∀ᵐ z ∂μ, f.1 z = a * (w z.1 * (Real.sqrt z.2 * S u z)) ∧
    f.2 z = c z.1 * (p z.1 * (Real.sqrt z.2 * S u z))

private theorem sumPrincipal {f g : H × H} {U u : V} (a : ℝ) (c w p : ℝ → ℝ)
    (hu : ∀ᵐ z ∂μ, S U z = 1)
    (hf : ∀ᵐ z ∂μ, f.1 z = a * w z.1 * Real.sqrt z.2 ∧ f.2 z = c z.1 * p z.1 * Real.sqrt z.2)
    (hg : IsCIRPrincipalCurrent (ν := ν) (rate := rate) j a c w p u g) :
    IsCIRPrincipalCurrent (ν := ν) (rate := rate) j a c w p (U + u) (f + g) := by
  filter_upwards [hu,hf,hg,Lp.coeFn_add f.1 g.1,Lp.coeFn_add f.2 g.2,
    Lp.coeFn_add (S U) (S u)] with z hz h₁ h₂ h₃ h₄ h₅
  rw [Prod.fst_add,Prod.snd_add,h₃,h₄,map_add,h₅]
  simp only [Pi.add_apply,hz,h₁.1,h₁.2,h₂.1,h₂.2]
  constructor <;> ring

end Spatial

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "K" => cirConstantCoefficientJet
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n

/-- Both principal sources read on one light trace at almost every time. -/
theorem cirPrincipalSources_ae {C : ℝ} (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (w p : Z) (x : X) (f g : J)
    (hf : P w p (K 0) (K A) (K 0) c f)
    (hg : R w p x (K 0) (K A) (K 0) c g) :
    ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) →
      IsCIRPrincipalCurrent (ν := ν) (rate := rate) (j : ℝ) A (c 0 t)
        W[w,0,t] W[p,0,t] (U+G[x] t) (F[f] t + F[g] t) := by
  have hc' (t : ℝ) : Measurable (c 0 t) :=
    (hc.measurable 0 (Nat.zero_le _)).comp (measurable_const.prodMk measurable_id)
  have he := hg.light_ae (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => measurable_const) hc' j
  filter_upwards [hf.light_pointwise_ae j,he] with t h₁ h₂ U hU
  refine sumPrincipal (j : ℝ) A (c 0 t) W[w,0,t] W[p,0,t] hU ?_ ?_
  · refine h₁.mono fun z hz => ?_
    simpa only [cirConstantCoefficientJet,ite_true,zero_mul,zero_add] using hz
  · refine h₂.mono fun z hz => ?_
    simpa only [cirConstantCoefficientJet,ite_true,zero_mul,zero_add] using hz

end DufetelleMath.MathematicalFinance
