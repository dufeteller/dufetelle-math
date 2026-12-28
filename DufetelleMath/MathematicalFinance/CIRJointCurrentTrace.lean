/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointSourceCorrection
import DufetelleMath.MathematicalFinance.CIRJointCurrent
import DufetelleMath.MathematicalFinance.CIRRemovePerturbedFlux

/-! Read both channels of a physical Leibniz action on a common light band. -/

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
local notation "P" => (ℝ → ℝ)
local notation "D" => (ℝ × ℝ → ℝ)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

private theorem jointCurrent_step {a : ℝ} {q c d w w' p p' : P} {b e k l : D}
    {u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)}
    (U : V) {f g s t m n o i : H × H}
    (hu : ∀ᵐ z ∂μ, S[0] U z = 1) (hx : S[1] U = 0)
    (hf : IsCIRPureCurrent (ν := ν) (rate := rate) j a q c d w w' p p' f)
    (hg : IsCIRProductCurrent (ν := ν) (rate := rate) j a q c d w w' p p' u g)
    (hm : IsCIRPrincipalCurrent (ν := ν) (rate := rate) j (cirNormalizedPriceFactor ν rate a)
      c w p (U+u) m)
    (hs : s = f+g) (ht : t = m) (hi : i = n + o)
    (hb : ∀ᵐ z ∂μ, n.1 z = b z * s.1 z) (hk : ∀ᵐ z ∂μ, n.2 z = k z * s.2 z)
    (he : ∀ᵐ z ∂μ, o.1 z = e z * t.1 z) (hl : ∀ᵐ z ∂μ, o.2 z = l z * t.2 z) :
    IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d w w' p p' b e k l (U+u) i := by
  have base := IsCIRProductCurrent.add (j := j) (IsCIRPureCurrent.on_one (j := j) hf hu hx) hg
  rw [← hs] at base
  rw [← ht] at hm
  rw [hi]
  exact isCIRJointCurrent_of_diagonal (ν := ν) (rate := rate) j _ _ _ _ base hm hb hk he hl

end Spatial

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n

local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "L[" dx "," snd "]" => @cirJointPairMultiplier T hT.le (n+1) dx snd
local notation "JAct" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q c

/-- Both product rules at the same time and on the same state. -/
def IsCIRJointCurrentTrace (d : Dir × Dir) (w p : Z) (x : X) (f : J) : Prop :=
  ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 →
    IsCIRJointCurrent (ν := ν) (rate := rate) (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      W[w,0,t] W[w,1,t] W[p,0,t] W[p,1,t]
      (L[false,false] d t) (L[true,false] d t) (L[false,true] d t) (L[true,true] d t)
      (U+G[x] t) (F[f] t)

theorem cirJointSourceAction_light {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (d : Dir × Dir) (w p : Z) (x : X) (f : J) (h : JAct d w p x f) :
    IsCIRJointCurrentTrace hν hr hT n a q c j d w p x f := by
  obtain ⟨f₀,f₁,g₀,g₁,v₀,v₁,hf,hf',hg,hg',hd,hd',hv⟩ := h
  have h₀ := IsCIRPairedPureSource.current_ae hν hr hT.le n a q c w p f₀ hf j
  have h₁ := IsCIRPairedProductSource.current_ae hν hr hT.le n a q c hq hc w p x g₀ hg j
  have h₂ := cirPrincipalSources_ae hν hr hT n a c j hc w p x f₁ g₁ hf' hg'
  have h₃ := cirSumInputs_light_ae hν hr n f₀ g₀ j
  have h₄ := cirSumInputs_light_ae hν hr n f₁ g₁ j
  have h₅ := cirSumInputs_light_ae hν hr n v₀ v₁ j
  have h₆ := hd.1 j
  have h₇ := hd'.1 j
  change f = cirSumInputs hν hr n v₀ v₁ at hv
  subst f
  refine ((h₀.and h₁).and ((h₂.and h₃).and ((h₄.and h₅).and (h₆.and h₇)))).mono ?_
  intro t ht U hU hX
  exact jointCurrent_step (ν := ν) (rate := rate) (j : ℝ) U hU hX ht.1.1 ht.1.2
    (ht.2.1.1 U hU) ht.2.1.2 ht.2.2.1.1 ht.2.2.1.2 ht.2.2.2.1.1 ht.2.2.2.1.2
    ht.2.2.2.2.1 ht.2.2.2.2.2

end DufetelleMath.MathematicalFinance
