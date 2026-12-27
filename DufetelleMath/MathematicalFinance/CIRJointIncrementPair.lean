/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCurrent

/-! Coefficient classes for the two-channel perturbation on the total state. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open private priceCurrentValue mixedCurrentValue
  from DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Φ" => cirFibreCurrentValue ν rate
local notation "P" => (ℝ → ℝ)
local notation "D" => (ℝ × ℝ → ℝ)
local notation "A[" a "]" => cirNormalizedPriceFactor ν rate a

local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "J" => cirLocalDivergencePair hν hr j

/-- Bounded classes multiplying the four terms in the divergence pair. -/
def IsCIRJointIncrement (a : ℝ) (q c d w w' p p' : P) (b e k l : D) (A B₀ C D₀ : B) : Prop :=
  ∀ᵐ z ∂μ, A z = a*(b z*w z.1) ∧
    B₀ z = a/2*(1+q z.1)*(b z*w z.1) + a/2*(b z*w' z.1 + e z*w z.1) ∧
    C z = c z.1*(k z*p z.1) ∧
    D₀ z = c z.1*(k z*p' z.1 + l z*p z.1) + d z.1*(k z*p z.1)

theorem IsCIRJointCurrent.eq_pair {a : ℝ} {q c d w w' p p' : P} {b e k l : D}
    {u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)}
    (f : H × H) (A B₀ C D₀ : B)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d w w' p p' b e k l u f)
    (hi : IsCIRJointIncrement (ν := ν) (rate := rate) j a q c d w w' p p' b e k l A B₀ C D₀) :
    f = J A B₀ C D₀ u := by
  have he : ∀ᵐ z ∂μ, f.1 z = (J A B₀ C D₀ u).1 z ∧ f.2 z = (J A B₀ C D₀ u).2 z := by
    filter_upwards [hf,hi,cirLocalDivergencePair_ae hν hr j A B₀ C D₀ u] with z h r t
    obtain ⟨hb,he,hk,hl⟩ := r
    rw [t.1,t.2,hb,he,hk,hl]
    exact ⟨h.1.trans (priceCurrentValue hν hr _ _ _ _ _ _ _).symm,
      h.2.trans (mixedCurrentValue (ν := ν) (rate := rate) _ _ _ _ _ _ _).symm⟩
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

end DufetelleMath.MathematicalFinance
