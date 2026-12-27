/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPrincipalCurrent

/-! Leibniz formula for diagonal joint perturbations of the two channels. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Φ" => cirFibreCurrentValue ν rate
local notation "P" => (ℝ → ℝ)
local notation "D" => (ℝ × ℝ → ℝ)
local notation "A[" a "]" => cirNormalizedPriceFactor ν rate a

/-- Each increment has a diagonal value and a horizontal derivative in
each channel. The derivatives here act on the total product. -/
def IsCIRJointCurrent (a : ℝ) (q c d w w' p p' : P) (b e k l : D) (u : V) (f : H × H) : Prop :=
  ∀ᵐ z ∂μ, f.1 z = Φ A[a] (A[a]*(1+q z.1)) (b z*w z.1) (b z*w' z.1 + e z*w z.1)
      z.2 (S[0] u z) (S[1] u z) ∧
    f.2 z = Φ (c z.1) (d z.1) (k z*p z.1) (k z*p' z.1 + l z*p z.1)
      z.2 (S[0] u z) (S[1] u z)

private theorem value_leibniz (a d b e w w' y u v : ℝ) :
    b * Φ a d w w' y u v + e * (a * (w * (Real.sqrt y * u))) =
      Φ a d (b*w) (b*w'+e*w) y u v := by
  unfold cirFibreCurrentValue
  ring

theorem isCIRJointCurrent_of_diagonal {a : ℝ} {q c d w w' p p' : P} {b e k l : D}
    {u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)}
    (f g h i : H × H)
    (hf : IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' u f)
    (hg : IsCIRPrincipalCurrent (ν := ν) (rate := rate) j A[a] c w p u g)
    (hb : ∀ᵐ z ∂μ, h.1 z = b z * f.1 z) (hk : ∀ᵐ z ∂μ, h.2 z = k z * f.2 z)
    (he : ∀ᵐ z ∂μ, i.1 z = e z * g.1 z) (hl : ∀ᵐ z ∂μ, i.2 z = l z * g.2 z) :
    IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d w w' p p' b e k l u (h+i) := by
  filter_upwards [hf,hg,hb,hk,he,hl,Lp.coeFn_add h.1 i.1,Lp.coeFn_add h.2 i.2]
    with z hf' hg' h₁ h₂ h₃ h₄ h₅ h₆
  rw [Prod.fst_add,Prod.snd_add,h₅,h₆,Pi.add_apply,Pi.add_apply,h₁,h₂,h₃,h₄,
    hf'.1,hf'.2,hg'.1,hg'.2]
  exact ⟨value_leibniz _ _ _ _ _ _ _ _ _,value_leibniz _ _ _ _ _ _ _ _ _⟩

end DufetelleMath.MathematicalFinance
