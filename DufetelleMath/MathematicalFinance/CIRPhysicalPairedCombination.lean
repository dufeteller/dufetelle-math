/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFibreLinearCombination
import DufetelleMath.MathematicalFinance.CIRPurePairedCombination
import DufetelleMath.MathematicalFinance.CIRPivotProductCombination
import DufetelleMath.MathematicalFinance.CIRReferenceProductSources

/-! Identification of paired product sources by heavy observations at order zero. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i,w])) 2 τ)
local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "G[" b "," k "]" => RealizesCIRFluxPair (T := T) hν hr b k
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "N" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n

local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "A[" z "]" => cirScalarBochnerJet hT (n+1) z
local notation "L[" x "]" => cirEnergyFibreSeq hν hr hT false (n+1) (x).val.1
local notation "H[" x "]" => cirEnergyFibreSeq hν hr hT true n (x).val.2

/-- Both product sources are required to realize all physical coordinates. -/
def IsCIRPairedProductSource (z p : Z) (x : X) (b c d e : B) (U : J) : Prop :=
  ∃ (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]),
    G[false,n+1] U.val.1 f₀ g₀ ∧ G[true,n] U.val.2 f₁ g₁ ∧
    IsCIRPivotSource hν hr false A[z] L[x] b c f₀ ∧ IsCIRPivotSource hν hr true A[z] H[x] b c f₁ ∧
    IsCIRPivotSource hν hr false A[p] L[x] d e g₀ ∧ IsCIRPivotSource hν hr true A[p] H[x] d e g₁

variable {hν hr hT n}
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT ι₀ ι₁ n

theorem HasCIRPairedPhysicalSource.exists_bounded {z p : Z} {x : X} {b c d e : B} {K : ℝ}
    (h : HasCIRPairedPhysicalSource hν hr n A[z] A[p] L[x] H[x] b c d e K) :
    ∃ U : J, R z p x b c d e U ∧ N U ≤ K := by
  obtain ⟨U,f,g,h,k,hU,rest⟩ := h
  exact ⟨U,⟨f,g,h,k,rest⟩,hU⟩

private theorem IsCIRPairedProductSource.heavy {z p : Z} {x : X} {b c d e : B} {U : J}
    (hu : R z p x b c d e U) :
    ∃ f g : Y[true], G[true,n] U.val.2 f g ∧
      IsCIRPivotSource hν hr true A[z] H[x] b c f ∧ IsCIRPivotSource hν hr true A[p] H[x] d e g := by
  obtain ⟨_,_,f,g,_,hu,_,hf,_,hg⟩ := hu
  exact ⟨f,g,hu,hf,hg⟩

attribute [local instance] cirPureSourceSmul cirPureSourceAdd cirPurePairedFluxSmul cirPurePairedFluxAdd

/-- Joint linearity in the two scalar multipliers for a fixed state. -/
theorem IsCIRPairedProductSource.linearCombination_left {z p w q : Z} {x : X} {b c d e : B} {U V W : J}
    (hu : R z p x b c d e U) (hv : R w q x b c d e V) (a r : ℝ)
    (hw : R (a • z + r • w) (a • p + r • q) x b c d e W) :
    W = a • U + r • V := by
  obtain ⟨f,g,eu,hf,hg⟩ := hu.heavy
  obtain ⟨h,k,ev,hh,hk⟩ := hv.heavy
  obtain ⟨l,m,ew,hl,hm⟩ := hw.heavy
  have h₁ := hf.linearCombination_left hh hl a r (cirScalarBochnerJet_linearCombination hT (n+1) a r z w)
  have h₂ := hg.linearCombination_left hk hm a r (cirScalarBochnerJet_linearCombination hT (n+1) a r p q)
  refine @cirPairedFluxJet_ext_heavy_zero ν rate T hν hr ι₀ ι₁ n W (a • U + r • V) (fun j => ?_)
  exact cirBochnerPair_linearCombination a r (eu j 0) (ev j 0) (ew j 0) (h₁ j) (h₂ j)

/-- Linearity in the physical state, with both scalar multipliers fixed. -/
theorem IsCIRPairedProductSource.linearCombination_right {z p : Z} {x y : X} {b c d e : B} {U V W : J}
    (hu : R z p x b c d e U) (hv : R z p y b c d e V) (a r : ℝ)
    (hw : R z p (@cirPairedEnergyJetCombination ν rate T hν hr hT ι₀ ι₁ n a r x y) b c d e W) :
    W = a • U + r • V := by
  obtain ⟨f,g,eu,hf,hg⟩ := hu.heavy
  obtain ⟨h,k,ev,hh,hk⟩ := hv.heavy
  obtain ⟨l,m,ew,hl,hm⟩ := hw.heavy
  have he := @cirEnergyFibreSeq_heavy_linearCombination ν rate T hν hr hT ι₀ ι₁ n a r x y
  have h₁ := hf.linearCombination_right hh hl a r he
  have h₂ := hg.linearCombination_right hk hm a r he
  refine @cirPairedFluxJet_ext_heavy_zero ν rate T hν hr ι₀ ι₁ n W (a • U + r • V) (fun j => ?_)
  exact cirBochnerPair_linearCombination a r (eu j 0) (ev j 0) (ew j 0) (h₁ j) (h₂ j)

end DufetelleMath.MathematicalFinance
