/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankProfileLift
import DufetelleMath.MathematicalFinance.CIRPhysicalMomentCoordinates

/-! The projected rank profile in the Bochner coordinates of the two scalar observations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "S[" j "]" => cirClosedEnergyGraph_component ν rate μ[j]
local notation "Z[" j "]" => cirProjectedRankProfile hν hr (j : ℝ)
local notation "H[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "P[" j "," h "]" => cirPivotFactorPairing hν hr (j : ℝ) false h
local notation "A[" j "," h "," i "]" => cirClosedEnergyFactorMoment hν hr (j : ℝ) false h i
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1

section Graph

variable (hT : 0 ≤ T) (s : ℕ) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "G" => (timeContinuousImageGraph hT (S[j] 0) : Type)
local notation "Y" => cirScalarBochnerJetDomain hT s
local notation "B[" z "]" => cirScalarBochnerJet hT s z j
local notation "M" => cirClosedEnergyMarginal hν hr (j : ℝ) false
local notation "Mx" => cirClosedEnergyMarginalDerivative hν hr (j : ℝ) false

/-- An order-zero observation of the pivot determines both the Bochner value and
its first price derivative by uniqueness in the compact weak tests. -/
theorem cirScalarBochnerJet_of_timeEnergyFactorMoment
    {ψ ψx : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    (u : G) (z : Y) (hz : ∀ t : Θ, ((z.val j).val.1 t).val 0 = P[j,hψ] (u.val.1 t)) :
    ∀ᵐ t ∂τ, B[z] 0 t = A[j,hψ,0] (u.val.2 t) ∧ B[z] 1 t = A[j,hψx,1] (u.val.2 t) := by
  let L := A[j,hψ,0]
  let D := A[j,hψx,1]
  have hw := continuous_cirScalarPriceWeight j
  have hw₀ := cirScalarPriceWeight_pos j
  filter_upwards [weightedScalarPriceTimeJet_trace_bochner_ae hw hw₀ hT s (z.val j) 0,
    cirTimeEnergyFactorMoment_trace_ae hν hr (j : ℝ) false hT hψ u,
    L.coeFn_compLpL u.val.2,cirScalarBochnerJet_weakTest hT s z j] with t hs ht hL hTest
  have h₀ : B[z] 0 t = L (u.val.2 t) := by
    have e := congrArg (fun f : Lp H[j] 2 τ => f t)
      (cirScalarBochnerJet_apply hT s z j (Nat.zero_le (s+1)))
    exact e.trans (hs.symm.trans ((hz (clampTimeInterval hT t)).trans (ht.trans hL)))
  refine ⟨h₀,?_⟩
  apply Lp.ext
  apply withDensity_absolutelyContinuous _ _ |>.ae_eq
  apply ae_eq_of_integral_contDiff_smul_eq (cirScalarBochnerJet_locallyIntegrable hT s z j 1 t)
    (locallyIntegrable_of_memLp_priceDensity hw hw₀ (Lp.memLp (D (u.val.2 t))))
  intro φ hφ hc
  have e := (hTest 0 (Nat.zero_lt_succ s) φ hφ hc).trans
    ((congrArg (fun f : H[j] => -(∫ x, f x*deriv φ x)) h₀).trans
      (cirClosedEnergyFactorPairing_price_weak hν hr (j : ℝ) false (u.val.2 t)
        hψS hψ hψx hMatch hφ hc).symm)
  simpa only [smul_eq_mul,mul_comm (φ _)] using e

private theorem factorMoment_one_eq_marginal (u : cirClosedEnergyGraph ν rate μ[j]) :
    A[j,hp,0] u = M u := by
  apply Lp.ext
  refine (cirClosedEnergyFactorMoment_ae hν hr (j : ℝ) false hp 0 u).trans ?_
  simpa only [one_mul] using (cirClosedEnergyMarginal_ae hν hr (j : ℝ) false u).symm

/-- Scalar calibration observations read on a light energy graph supply the two
first coordinates of the rank profile, with no restriction on the marginal. -/
theorem cirProjectedRankProfile_scalarBochnerJet_ae (u : G) (p k : Y)
    (hM : ∀ t : Θ, ((p.val j).val.1 t).val 0 = P[j,hp] (u.val.1 t))
    (hK : ∀ t : Θ, ((k.val j).val.1 t).val 0 = P[j,hk] (u.val.1 t)) :
    ∀ᵐ t ∂τ,
      (S[j] 0 (Z[j] (u.val.2 t)) =ᵐ[μ[j]] fun z => B[k] 0 t z.1 - B[p] 0 t z.1) ∧
      (S[j] 1 (Z[j] (u.val.2 t)) =ᵐ[μ[j]] fun z =>
        Real.sqrt (rate*z.2/ν)*(B[k] 1 t z.1 - B[p] 1 t z.1)) ∧
      S[j] 2 (Z[j] (u.val.2 t)) = 0 := by
  have hm := cirRelativeMarginalScalarMomentProfiles hν hr
  have hf := cirRelativeFactorScalarMomentProfiles hν hr
  have hs : ContDiff ℝ ∞ (fun y : ℝ => rate*y/ν) := (contDiff_const.mul contDiff_id).div_const ν
  filter_upwards [cirScalarBochnerJet_of_timeEnergyFactorMoment hν hr hT s j
      contDiff_const hp hm.2.1 hm.2.2.1 u p hM,
    cirScalarBochnerJet_of_timeEnergyFactorMoment hν hr hT s j
      hs hk hf.2.1 hf.2.2.1 u k hK] with t h₁ h₂
  have hp₀ : B[p] 0 t = M (u.val.2 t) := h₁.1.trans (factorMoment_one_eq_marginal hν hr j _)
  have hp₁ : B[p] 1 t = Mx (u.val.2 t) := h₁.2
  have h := cirProjectedRankProfile_components hν hr (j : ℝ) (u.val.2 t)
  refine ⟨h.1.mono fun z hz => hz.trans ?_,h.2.1.mono fun z hz => hz.trans ?_,h.2.2⟩
  · exact congrArg₂ (fun f g : H[j] => f z.1 - g z.1) h₂.1.symm hp₀.symm
  · exact congrArg₂ (fun f g : H[j] => Real.sqrt (rate*z.2/ν)*(f z.1 - g z.1)) h₂.2.symm hp₁.symm

end Graph

variable (hT : 0 < T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "B[" n "," j "," z "]" => cirScalarBochnerJet hT.le (n+1) z j
local notation "U[" n "," j "," u "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (u).val.1).val.2

/-- The order-zero trace identities of the two physical moment operators
give all three coordinates of the projected rank profile in the light band. -/
theorem cirPairedEnergyJet_projectedRankProfile_ae (n : ℕ) (j : ℤ) (u : X[n]) (p k : Y[n])
    (hM : ∀ t : Θ, cirScalarMomentRead hT n j t 0 p = cirPairedMomentTrace hν hr hT n hp j t 0 u)
    (hK : ∀ t : Θ, cirScalarMomentRead hT n j t 0 k = cirPairedMomentTrace hν hr hT n hk j t 0 u) :
    ∀ᵐ t ∂τ,
      (S[j] 0 (Z[j] (U[n,j,u] t)) =ᵐ[μ[j]] fun z => B[n,j,k] 0 t z.1 - B[n,j,p] 0 t z.1) ∧
      (S[j] 1 (Z[j] (U[n,j,u] t)) =ᵐ[μ[j]] fun z =>
        Real.sqrt (rate*z.2/ν)*(B[n,j,k] 1 t z.1 - B[n,j,p] 1 t z.1)) ∧
      S[j] 2 (Z[j] (U[n,j,u] t)) = 0 :=
  cirProjectedRankProfile_scalarBochnerJet_ae hν hr hT.le (n+1) j
    (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j u.val.1) p k hM hK

end DufetelleMath.MathematicalFinance
