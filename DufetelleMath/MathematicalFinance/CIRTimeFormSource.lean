/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointTimeForm
import DufetelleMath.MathematicalFinance.CIRVerticalTimeForm

/-! Physical pairs for the horizontal and vertical corrections at a fixed date. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

open private priceCurrentValue mixedCurrentValue
  from DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "P" => (ℝ → ℝ)
local notation "U" => (ℝ × ℝ → ℝ)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

/-- The selected horizontal form is induced by its joint physical current,
for any representative of the prescribed reference score. -/
theorem IsCIRJointTimeForm.pairSource {a : ℝ} {q c d w w' p p' : P} {b e k l : U} {A : Y}
    (h : IsCIRJointTimeForm hν hr j a q c d w w' p p' b e k l A)
    (u : V) (L : B) (hL : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) :
    ∃ f : H × H, IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d w w' p p' b e k l u f ∧
      A u = cirPhysicalFluxPairSource hν hr j false L 0 f := by
  obtain ⟨α,β,γ,δ,L',rfl,hI,hL'⟩ := h
  have he : L' = L := Lp.ext ((hL'.and hL).mono fun _ hz => hz.1.trans hz.2.symm)
  subst L'
  refine ⟨cirLocalDivergencePair hν hr j α β γ δ u,?_,
    cirJointCurrentForm_apply hν hr j α β γ δ L u⟩
  filter_upwards [hI,cirLocalDivergencePair_ae hν hr j α β γ δ u] with z hi ht
  obtain ⟨hα,hβ,hγ,hδ⟩ := hi
  rw [ht.1,ht.2,hα,hβ,hγ,hδ]
  exact ⟨priceCurrentValue hν hr _ _ _ _ _ _ _,
    mixedCurrentValue (ν := ν) (rate := rate) _ _ _ _ _ _ _⟩

/-- At each selected date the vertical form has the physical current of the
total state. Its horizontal channel vanishes for every reference score. -/
theorem IsCIRVerticalTimeForm.pairSource (hT : 0 ≤ T) {z : cirFactorDirections T}
    {i : Icc (0 : ℝ) T} {A : Y} (h : IsCIRVerticalTimeForm hν hr ξ j z i A)
    (u : V) (L : B) :
    ∃ f : H × H, (f.1 = 0 ∧ f.2 =ᵐ[μ] fun r => cirVerticalCurrentValue ν rate hT ξ
      (cirFactorDirectionE z) (cirFactorDirectionB z) i.val r (S[0] u r) (S[2] u r)) ∧
      A u = cirPhysicalFluxPairSource hν hr j false L 0 f := by
  obtain ⟨⟨a,d,b⟩,rfl,hv⟩ := h
  refine ⟨(0,cirPerturbedVerticalFluxHardy hν hr j false a d b u),⟨rfl,?_⟩,
    (cirPhysicalFluxPairSource_vertical hν hr j a d b L u).symm⟩
  filter_upwards [hv,cirPerturbedVerticalFluxHardy_ae hν hr j false a d b u,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with r he hf hr'
  refine hf.trans ?_
  rw [cirVerticalCurrentValue_eq_multipliers hT ν rate ξ z i.val r hr',he.1,he.2.1,he.2.2]
  dsimp only [cirFactorStateMultiplier,cirFactorGradientMultiplier]
  rw [projIcc_of_mem hT i.prop,add_comm,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_assoc _ (2 * _) 2,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end DufetelleMath.MathematicalFinance
