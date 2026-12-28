/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFibreSeq
import DufetelleMath.MathematicalFinance.CIRFactorFibreRestriction
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetExt
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Quadratic budgets in the original paired energy norm for two-weight products. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem enlargeFibreBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : Measure ℝ} {n : ℕ} {B C : ℝ}
    {v : ∀ i : ℤ, ℕ → Lp (Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i))) 2 τ}
    (h : IsCIRFibreJet v n B) (hBC : B ≤ C) : IsCIRFibreJet v n C :=
  ⟨fun i d hd => (h.bound i d hd).trans hBC,h.centers,h.tests⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "γ[" b "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if b then 1+y else 1))
local notation "H[" b "]" => (Lp ℝ 2 (γ[b]) : Type)
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i])) 2 τ)
local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

/-- The superposition of a scalar jet with a physical pair is controlled by
the common paired norm once the low orders have their pivot identifications. -/
theorem hasCIRTwoWeightFibreProduct_of_energy (n : ℕ) {z : Z} {B : ℝ} (hB : 0 ≤ B)
    (hz : IsCIRScalarProductInput z (n+1) B) (u : P[n])
    (ht : ∀ (i : ℤ) (d : ℕ), d ≤ 2 → ∀ᵐ t ∂τ, ‖J[false,n+1,u.val.1] i d t‖ ≤ N[n,u])
    (he : ∀ i : ℤ, ∀ᵐ t ∂τ, (cirFactorFibreRestrictHeavy ν rate ∘ J[true,n,u.val.2] i 0 t)
      =ᵐ[volume] J[false,n+1,u.val.1] i 0 t) :
    HasCIRTwoWeightFibreProduct z J[false,n+1,u.val.1] J[true,n,u.val.2]
      (cirFactorFibreRestrictHeavy ν rate) (n+1)
      (cirLightFibreProductBound (n+1) B (cirEnergyFibreBound ν rate false * N[n,u]) N[n,u])
      (cirHeavyFibreProductBound (n+1) B (cirEnergyFibreBound ν rate true * N[n,u])) := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  let _ : ∀ i : ℤ, IsFiniteMeasure (μ[i]) := fun i => cirPriceBandMeasure_finite i
  let _ : ∀ i : ℤ, SecondCountableTopology (Lp (H[false]) 2 (μ[i])) := fun _ => inferInstance
  let _ : ∀ i : ℤ, SecondCountableTopology (Lp (H[true]) 2 (μ[i])) := fun _ => inferInstance
  have ha := (norm_nonneg _).trans (norm_cirEnergyJetCoord_le hν hr hT false (n+1) u.val.1 0 0)
  have hn : 0 ≤ N[n,u] := ha.trans (le_max_left _ _)
  have hk (b : Bool) : 0 ≤ cirEnergyFibreBound ν rate b :=
    le_max_of_le_left (Real.sqrt_nonneg _)
  exact hasCIRTwoWeightFibreProduct_of_jets (cirFactorFibreRestrictHeavy ν rate)
    (Nat.succ_pos n) hB hn hz
    (enlargeFibreBound (isCIRFibreJet_of_energy hν hr hT false (n+1) u.val.1)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (hk false)))
    (enlargeFibreBound (isCIRFibreJet_of_energy hν hr hT true n u.val.2)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hk true))) ht he

end DufetelleMath.MathematicalFinance
