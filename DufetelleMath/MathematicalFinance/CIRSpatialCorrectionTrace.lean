/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialCorrectionGenerator
import DufetelleMath.MathematicalFinance.CIRJointCurrentTrace
import DufetelleMath.MathematicalFinance.CIRFullScalarBounds
import DufetelleMath.MathematicalFinance.CIRVerticalField

/-! Classical spatial representatives for the three currents of the additional source. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Total" => @IsCIRTotalSourceCorrection ν rate T hν hr hT ι₀ ι₁ n A q c
local notation "Full[" hs "," w "]" => cirFullScalarProfile hT n hs w
local notation "Vert" => @IsCIRBoundedVerticalSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "JAct" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q c
local notation "Eval[" hs "," w "]" =>
  (fun z : Θ × ℝ => scalarPriceRepresentative hT.le hs w z.1 z.2)
local notation "cl[" t "]" => clampTimeInterval hT.le t
local notation "W[" w "," t "]" => (fun x : ℝ => 1 + (w) ((t),x))
local notation "L[" dx "," snd "]" => @cirJointPairMultiplier T hT.le (n+1) dx snd

private theorem bochner_eq {w w' f g : ℝ → ℝ}
    (h : w =ᵐ[volume] f ∧ w' =ᵐ[volume] deriv f) (he : f = g) :
    w =ᵐ[volume] g ∧ w' =ᵐ[volume] deriv g := he ▸ h

private theorem full_profile_ae (hs : 2 ≤ n+1) (w : Z) :
    ∀ᵐ t ∂τ, (cirScalarBochnerJet hT.le (n+1) Full[hs,w] j 0 t =ᵐ[volume]
      (fun y => 1 + scalarPriceRepresentative hT.le hs w cl[t] y)) ∧
      (cirScalarBochnerJet hT.le (n+1) Full[hs,w] j 1 t =ᵐ[volume]
        deriv (fun y => 1 + scalarPriceRepresentative hT.le hs w cl[t] y)) := by
  refine (scalarPriceRepresentative_bochner_ae hT.le hs Full[hs,w] j).mono fun t ht => ?_
  have he := scalarPriceRepresentative_full hT n hs w cl[t]
  unfold IsCIRFullScalarValue at he
  exact bochner_eq ht he

omit ι₁ in
private theorem horizontal_at (m : Dir × Dir) (w p : Θ × ℝ → ℝ) (t : ℝ)
    (ht : t ∈ Ioc 0 T) (hd : ∀ y, HasDerivAt (c 0 t) (c 1 t y) y)
    (u : V) (f : H × H)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) (j : ℝ) a (q 0 t) (c 0 t)
      (cirCovarianceSourceValueJet c q 0 t)
      W[w,cl[t]] (deriv W[w,cl[t]]) W[p,cl[t]] (deriv W[p,cl[t]])
      (L[false,false] m t) (L[true,false] m t) (L[false,true] m t) (L[true,true] m t) u f) :
    IsCIRHorizontalCorrection (ν := ν) (rate := rate) (j : ℝ) a (q 0 t)
      (c 0 cl[t].val) w p m cl[t] u f := by
  have he : cirCovarianceSourceValueJet c q 0 t =
      fun y => deriv (c 0 t) y + c 0 t y * q 0 t y := by
    funext y
    rw [cirCovarianceSourceValueJet_zero, (hd y).deriv]
  have hi := Ioc_subset_Icc_self ht
  rw [clampTimeInterval_apply_of_mem hT.le hi]
  unfold cirJointPairMultiplier at hf
  rw [he,clampTimeInterval_apply_of_mem hT.le hi,projIcc_of_mem hT.le hi] at hf
  exact hf

private def HorizontalTrace (hs : 2 ≤ n+1) (m : Dir × Dir) (w p : Z) (x : X) (f : J) : Prop :=
  ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 →
    IsCIRHorizontalCorrection (j : ℝ) a (q 0 t) (c 0 cl[t].val) Eval[hs,w] Eval[hs,p]
      m cl[t] (U+G[x] t) (F[f] t)

private theorem horizontal_trace (hs : 2 ≤ n+1) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (m : Dir × Dir) (w p : Z) (x : X) (f : J) (hf : JAct m Full[hs,w] Full[hs,p] x f) :
    HorizontalTrace hν hr hT n a q c j hs m w p x f := by
  have h₀ := cirJointSourceAction_light hν hr hT n a q c j hq hc m Full[hs,w] Full[hs,p] x f hf
  have h₁ := full_profile_ae hT n j hs w
  have h₂ := full_profile_ae hT n j hs p
  have hi : ∀ᵐ t ∂τ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  refine ((hi.and hc.deriv).and (h₀.and (h₁.and h₂))).mono fun t ht U hU hX => ?_
  exact horizontal_at hT n a q c j m Eval[hs,w] Eval[hs,p] t ht.1.1
    (ht.1.2 0 (Nat.zero_lt_succ _)) _ _
    (IsCIRJointCurrent.representatives (j : ℝ) _ _ (ht.2.1 U hU hX)
      ht.2.2.1.1 ht.2.2.1.2 ht.2.2.2.1 ht.2.2.2.2)

private def VerticalTrace (ξ : ℝ) (d : cirFactorDirections T) (x : X) (v : J) : Prop :=
  ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[2] U = 0 →
    (F[v] t).1 = 0 ∧ (F[v] t).2 =ᵐ[μ] fun z => cirVerticalCurrentValue ν rate hT.le ξ
      (cirFactorDirectionE d) (cirFactorDirectionB d) cl[t].val z
        (S[0] (U+G[x] t) z) (S[2] (U+G[x] t) z)

omit ι₁ in
private theorem vertical_at (ξ : ℝ) (d : cirFactorDirections T) (t : ℝ) (ht : t ∈ Ioc 0 T)
    (u U : V) (f : H × H)
    (hf : f.1 = 0 ∧ f.2 =ᵐ[μ] fun z => cirVerticalCurrentValue ν rate hT.le ξ
      (cirFactorDirectionE d) (cirFactorDirectionB d) t z (1 + S[0] u z) (S[2] u z))
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hY : S[2] U = 0) :
    f.1 = 0 ∧ f.2 =ᵐ[μ] fun z => cirVerticalCurrentValue ν rate hT.le ξ
      (cirFactorDirectionE d) (cirFactorDirectionB d) cl[t].val z
        (S[0] (U+u) z) (S[2] (U+u) z) := by
  refine ⟨hf.1,hf.2.trans ?_⟩
  have hw : S[0] (U+u) =ᵐ[μ] fun z => 1 + S[0] u z := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (S[0] U) (S[0] u),hU] with z hz h
    exact hz.trans (congrArg (· + S[0] u z) h)
  have hy : S[2] (U+u) = S[2] u := by rw [map_add,hY,zero_add]
  filter_upwards [hw] with z hz
  rw [clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self ht),hz,hy]

private theorem vertical_trace (ξ : ℝ) (d : cirFactorDirections T) (x : X) (v : J)
    (hv : Vert ξ d x v) : VerticalTrace hν hr hT n j ξ d x v := by
  have h₀ := IsCIRBoundedVerticalSource.lightRead hν hr hT.le hv j
  have hi : ∀ᵐ t ∂τ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  exact (hi.and h₀).mono fun t ht U hU hY =>
    vertical_at hT j ξ d t ht.1 (G[x] t) U (F[v] t) ht.2 hU hY

local notation "μᵢ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "Sᵢ[" j "," k "]" => cirClosedEnergyGraph_component ν rate μᵢ[j] k
local notation "Fᵢ[" j "," U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "Gᵢ[" j "," x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2

/-- The extra input is read on a common light representative. -/
def HasCIRSpatialCorrectionTrace (hs : 2 ≤ n+1) (ξ : ℝ)
    (u : Param) (w p : Z) (x : X) (f : J) (j : ℤ) : Prop :=
    ∀ᵐ t ∂τ, ∀ U : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (j : ℝ) false),
      (∀ᵐ z ∂μᵢ[j], Sᵢ[j,0] U z = 1) → Sᵢ[j,1] U = 0 → Sᵢ[j,2] U = 0 →
      HasCIRSpatialCorrection (j : ℝ) hT.le a ξ (q 0 t) (c 0) Eval[hs,w] Eval[hs,p]
        u cl[t] (U+Gᵢ[j,x] t) (Fᵢ[j,f] t)

/-- The extra physical source is precisely the two horizontal corrections
and the vertical current on a common representative of the total state. -/
theorem cirTotalSourceCorrection_spatial (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (u : Param) (w p : Z) (x : X) (f : J)
    (hf : Total (ξ * Real.sqrt (a*rate/ν)) ξ u Full[hs,w] Full[hs,p] x f) (j : ℤ) :
    HasCIRSpatialCorrectionTrace hν hr hT n a q c hs ξ u w p x f j := by
  obtain ⟨z,v,hz,hv,rfl⟩ := hf
  obtain ⟨m,l,r,s,hm,hf,hg,rfl⟩ := hz
  have ref := horizontal_trace hν hr hT n a q c j hs hq hc m w p x r hf
  let b := ξ * Real.sqrt (a*rate/ν)
  have unit := horizontal_trace hν hr hT n a q (cirConstantCoefficientJet b) j hs hq
    (isCIRBoundedPriceJet_const τ (n+2) b) l w p x s hg
  have vert := vertical_trace hν hr hT n j ξ u.1 x v hv
  have h₀ := cirSumInputs_light_ae hν hr n r s j
  have h₁ := cirSumInputs_light_ae hν hr n (cirSumInputs hν hr n r s) v j
  refine (h₁.and (h₀.and (vert.and (ref.and unit)))).mono fun t ht U hU hX hY => ?_
  exact ⟨m,l,Fᵢ[j,r] t,Fᵢ[j,s] t,Fᵢ[j,v] t,hm,ht.2.2.2.1 U hU hX,ht.2.2.2.2 U hU hX,
    ht.2.2.1 U hU hY,ht.1.trans (congrArg (· + Fᵢ[j,v] t) ht.2.1)⟩

end DufetelleMath.MathematicalFinance
