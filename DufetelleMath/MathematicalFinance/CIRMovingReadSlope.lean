/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankMomentTrace
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace

/-! Recover the first price derivative of a physical moment from the scalar weak tests. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (s : ℕ) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "G" => (timeContinuousImageGraph hT S : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Y" => cirScalarBochnerJetDomain hT s
local notation "B[" z "]" => cirScalarBochnerJet hT s z j
local notation "A[" h "," i "]" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false h i
local notation "Pair" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "π₀" => clampTimeInterval hT

def HasCIRScalarPhysicalMomentSlope {ψ ψx : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ) : Prop :=
  ∀ (u : ℝ → V) (z : Y)
    (_hz : ∀ᵐ t ∂τ, ((z.val j).val.1 (π₀ t)).val 0 = A[hψ,0] (u t)),
    ∀ᵐ t ∂τ, B[z] 0 t = A[hψ,0] (u t) ∧ B[z] 1 t = A[hψx,1] (u t)

theorem cirScalarBochnerJet_of_physicalMoment
    {ψ ψx : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) :
    HasCIRScalarPhysicalMomentSlope hν hr hT s j hψ hψx := by
  intro u z hz
  let L := A[hψ,0]
  let D := A[hψx,1]
  have hw := continuous_cirScalarPriceWeight j
  have hw₀ := cirScalarPriceWeight_pos j
  filter_upwards [weightedScalarPriceTimeJet_trace_bochner_ae hw hw₀ hT s (z.val j) 0,
    hz,cirScalarBochnerJet_weakTest hT s z j] with t hs ht hTest
  have h₀ : B[z] 0 t = L (u t) := by
    have e := congrArg (fun f : Lp H 2 τ => f t)
      (cirScalarBochnerJet_apply hT s z j (Nat.zero_le (s+1)))
    exact e.trans (hs.symm.trans ht)
  refine ⟨h₀,?_⟩
  apply Lp.ext
  apply withDensity_absolutelyContinuous _ _ |>.ae_eq
  apply ae_eq_of_integral_contDiff_smul_eq (cirScalarBochnerJet_locallyIntegrable hT s z j 1 t)
    (locallyIntegrable_of_memLp_priceDensity hw hw₀ (Lp.memLp (D (u t))))
  intro φ hφ hc
  have e := (hTest 0 (Nat.zero_lt_succ s) φ hφ hc).trans
    ((congrArg (fun f : H => -(∫ x, f x*deriv φ x)) h₀).trans
      (cirClosedEnergyFactorPairing_price_weak hν hr (j:ℝ) false (u t)
        hψS hψ hψx hMatch hφ hc).symm)
  simpa only [smul_eq_mul,mul_comm (φ _)] using e

end DufetelleMath.MathematicalFinance
