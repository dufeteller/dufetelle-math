/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedPureSource
import DufetelleMath.MathematicalFinance.CIRPureSourceLinearObservation
import DufetelleMath.MathematicalFinance.CIRWeakFluxJetExt

/-! Identification of paired pure sources from their heavy order-zero observations. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Pairing square-time coordinates preserves a prescribed combination. -/
theorem cirBochnerPair_linearCombination {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V W : Lp (X × X) 2 μ} {f g h k l m : Lp X 2 μ}
    (a r : ℝ) (hu : U = bochnerPair f g) (hv : V = bochnerPair h k)
    (hw : W = bochnerPair l m) (hl : l = a • f + r • h) (hm : m = a • g + r • k) :
    W = a • U + r • V := by
  rw [hw, hl, hm, hu, hv]
  unfold bochnerPair
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_add, smul_add, add_add_add_comm]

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

/-- The two normalized pure fluxes with their physical observations, without a norm bound. -/
def IsCIRPairedPureSource (z p : Z) (b c d e : B) (U : J) : Prop :=
  ∃ (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]),
    G[false,n+1] U.val.1 f₀ g₀ ∧ G[true,n] U.val.2 f₁ g₁ ∧
    IsCIRPurePivotSource hν hr hT false (n+1) z b c f₀ ∧ IsCIRPurePivotSource hν hr hT true (n+1) z b c f₁ ∧
    IsCIRPurePivotSource hν hr hT false (n+1) p d e g₀ ∧ IsCIRPurePivotSource hν hr hT true (n+1) p d e g₁

/-- The same relation on the product of the two scalar data spaces. -/
def IsCIRPairedPureSourceOnProduct (b c d e : B) (x : Z × Z) (U : J) : Prop :=
  @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n x.1 x.2 b c d e U

variable {hν hr hT n}

/-- Extract a paired source with exactly the original bound. -/
theorem HasCIRPairedPureSource.exists_bounded {z p : Z} {b c d e : B} {K : ℝ} (h : @HasCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n z p b c d e K) :
    ∃ U : J, @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n z p b c d e U ∧ N U ≤ K := by
  obtain ⟨U,f,g,h,k,hU,rest⟩ := h
  exact ⟨U,⟨f,g,h,k,rest⟩,hU⟩

private theorem IsCIRPairedPureSource.heavy {z p : Z} {b c d e : B} {U : J} (hu : @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n z p b c d e U) :
    ∃ f g : Y[true], G[true,n] U.val.2 f g ∧
      IsCIRPurePivotSource hν hr hT true (n+1) z b c f ∧ IsCIRPurePivotSource hν hr hT true (n+1) p d e g := by
  obtain ⟨_,_,f,g,_,hu,_,hf,_,hg⟩ := hu
  exact ⟨f,g,hu,hf,hg⟩

attribute [local instance] cirPureSourceSmul cirPureSourceAdd

@[instance_reducible] private def groupedFluxSmul {X : Type} [NormedAddCommGroup X]
    (M : NormedSpace ℝ X) : HSMul ℝ X X := by
  letI := M
  infer_instance

variable (hν hr n)
noncomputable local instance cirPurePairedFluxSmul : HSMul ℝ J J :=
  @groupedFluxSmul _ (@cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n).1 (@cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n).2

noncomputable local instance cirPurePairedFluxAdd : HAdd J J J :=
  @instHAdd J (@cirPairedFluxJetGroup ν rate T hν hr ι₀ ι₁ n).toAdd
variable {hν hr n}

/-- Linear combinations of the two inputs determine the linear combination of the
whole paired jet, including the additional weak derivative at the light weight. -/
theorem IsCIRPairedPureSource.linearCombination_eq {z p w q : Z} {b c d e : B} {U V W : J}
    (hu : @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n z p b c d e U)
    (hv : @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n w q b c d e V) (a r : ℝ)
    (hw : @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n (a • z + r • w) (a • p + r • q) b c d e W) :
    W = a • U + r • V := by
  obtain ⟨f,g,eu,hf,hg⟩ := hu.heavy
  obtain ⟨h,k,ev,hh,hk⟩ := hv.heavy
  obtain ⟨l,m,ew,hl,hm⟩ := hw.heavy
  have h₁ := (hf.linearCombination_iff hh a r).mp hl
  have h₂ := (hg.linearCombination_iff hk a r).mp hm
  refine @cirPairedFluxJet_ext_heavy_zero ν rate T hν hr ι₀ ι₁ n W (a • U + r • V) (fun j => ?_)
  exact cirBochnerPair_linearCombination a r (eu j 0) (ev j 0) (ew j 0) (h₁ j) (h₂ j)

end DufetelleMath.MathematicalFinance
