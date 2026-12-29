/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReadGraph

/-! The projected physical rank and its first price moment from the moving scalar observations. -/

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

variable {δ : ℝ} (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < δ) (ha : ∀ t, δ ≤ α t)
local notation "p[" h "]" => cirMovingGammaPath α hd ha h
local notation "D[" t "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false (α (π₀ t))
  (hd.le.trans (ha (π₀ t)))
local notation "Q" => cirConstantMarginalProjection hν hr (j:ℝ) false
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1

local notation "M" => cirClosedEnergyMarginal hν hr (j:ℝ) false
local notation "Mx" => cirClosedEnergyMarginalDerivative hν hr (j:ℝ) false
local notation "U[" u "," t "]" => D[t] ((u).val.2 t)
local notation "P[" u "," t "]" => (U[u,t] - (Q (U[u,t])).val)

private theorem read_one (u : V) : A[hp,0] u = M u := by
  apply Lp.ext
  refine (cirClosedEnergyFactorMoment_ae hν hr (j:ℝ) false hp 0 u).trans ?_
  simpa only [one_mul] using (cirClosedEnergyMarginal_ae hν hr (j:ℝ) false u).symm

def HasCIRMovingProjectedRead : Prop :=
  ∀ (u : G) (m k : Y)
    (_hm : ∀ t : Θ, ((m.val j).val.1 t).val 0 = Pair (p[hp] t) (u.val.1 t))
    (_hk' : ∀ t : Θ, ((k.val j).val.1 t).val 0 = Pair (p[hk] t) (u.val.1 t)),
    ∀ᵐ t ∂τ, K P[u,t] = B[k] 0 t - B[m] 0 t ∧ Kx P[u,t] = B[k] 1 t - B[m] 1 t

theorem cirMovingRead_projected : HasCIRMovingProjectedRead hν hr hT s j α hd ha := by
  intro u m k hm hk'
  have hm₀ := cirRelativeMarginalScalarMomentProfiles hν hr
  have hk₀ := cirRelativeFactorScalarMomentProfiles hν hr
  have hs : ContDiff ℝ ∞ (fun y : ℝ => rate*y/ν) := (contDiff_const.mul contDiff_id).div_const ν
  filter_upwards [cirMovingRead_bochner hν hr hT s j α hd ha
      contDiff_const hp hm₀.2.1 hm₀.2.2.1 u m hm,
    cirMovingRead_bochner hν hr hT s j α hd ha
      hs hk hk₀.2.1 hk₀.2.2.1 u k hk'] with t h₁ h₂
  have h₀ : B[m] 0 t = M (U[u,t]) := h₁.1.trans (read_one hν hr j _)
  have hx : B[m] 1 t = Mx (U[u,t]) := h₁.2
  have e := cirRankProfileMoments_constantMeanLift hν hr (j:ℝ) (U[u,t])
  constructor
  · exact (map_sub (K) _ _).trans (congrArg₂ (·-·) h₂.1.symm (e.1.trans h₀.symm))
  · exact (map_sub (Kx) _ _).trans (congrArg₂ (·-·) h₂.2.symm (e.2.trans hx.symm))

end DufetelleMath.MathematicalFinance
