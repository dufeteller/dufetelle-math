/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentRepresentatives
import DufetelleMath.MathematicalFinance.CIRCurrentObservation
import DufetelleMath.MathematicalFinance.CIRScalarSlice

/-! The pure flux of the unit scalar field represents the local equation
at the stationary reference on the light energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)

private theorem stationaryCenterDivergence_ae (μ : Measure (ℝ × ℝ))
    {n : ℕ} {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    ∀ᵐ t ∂τ, Continuous (q 0 t) ∧ ContDiff ℝ 1 (c 0 t) ∧
      ∃ D : Lp ℝ ⊤ μ, (∀ᵐ z ∂μ, D z = cirCovarianceSourceValueJet c q 0 t z.1) ∧
        ∀ᵐ z ∂μ, D z = deriv (c 0 t) z.1 + c 0 t z.1 * q 0 t z.1 := by
  let E := cirCovarianceSourceValueJet c q
  have he := isCIRBoundedPriceJet_covarianceValue hc hq
  filter_upwards [hq.deriv,hc.deriv,he.bound] with t h₁ h₂ hb
  have hq' : Continuous (q 0 t) :=
    continuous_iff_continuousAt.mpr fun x => (h₁ 0 (Nat.zero_lt_succ _) x).continuousAt
  have hd (x : ℝ) : HasDerivAt (c 0 t) (c 1 t x) x := h₂ 0 (Nat.zero_lt_succ _) x
  have hc' : ContDiff ℝ 1 (c 0 t) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,?_⟩
    rw [show deriv (c 0 t) = c 1 t from funext fun x => (hd x).deriv]
    exact continuous_iff_continuousAt.mpr fun x => (h₂ 1 (by omega) x).continuousAt
  have hm : Measurable (fun z : ℝ × ℝ => E 0 t z.1) :=
    (he.measurable 0 (Nat.zero_le _)).comp (measurable_const.prodMk measurable_fst)
  have he' : MemLp (fun z : ℝ × ℝ => E 0 t z.1) ⊤ μ :=
    memLp_top_of_bound hm.aestronglyMeasurable _
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb 0 (Nat.zero_le _) z.1))
  refine ⟨hq', hc', _, he'.coeFn_toLp, he'.coeFn_toLp.mono fun z hz => ?_⟩
  exact hz.trans ((cirCovarianceSourceValueJet_zero (c := c) (q := q) t z.1).trans
    (congrArg (· + c 0 t z.1 * q 0 t z.1) (hd z.1).deriv.symm))

variable (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT (n+1) z j i t
local notation "F[" f "]" => cirFluxJetCoord hν hr false (n+1) (f).val.1 0 j
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr (j : ℝ) false l 0
local notation "Loc[" ξ "]" => cirLocalSpatialForm hν hr ξ (j : ℝ) false

/-- At almost every date the unmodified pure source for the unit scalar
field is exactly the local form on the unit state. The same exceptional
set works for every realization of the physical coefficient classes. -/
theorem cirStationaryCenterEquation_ae {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (z : Z) (f : J) (hf : P z z (cirConstantCoefficientJet A) D c E f)
    (hz : IsCIRScalarCenter hT (n+1) z) :
    ∀ᵐ t ∂τ, ∀ (ξ : ℝ) (U : V) (b e k L : B),
      (∀ᵐ θ ∂μ, S[0] U θ = 1) → S[1] U = 0 → S[2] U = 0 →
      (∀ᵐ θ ∂μ, b θ = a) → (∀ᵐ θ ∂μ, e θ = a/2 * (1 + q 0 t θ.1)) →
      (∀ᵐ θ ∂μ, k θ = c 0 t θ.1) →
      (∀ᵐ θ ∂μ, L θ = cirPriceBandScore j θ.1 - q 0 t θ.1) →
      R[L] (F[f] t) = Loc[ξ] b e k L 0 0 U := by
  have hf' := IsCIRPairedPureSource.current_ae hν hr hT n a q c z z f hf j
  filter_upwards [hf',hz.bochner_ae j,stationaryCenterDivergence_ae μ hq hc]
    with t ht hu h ξ U b e k L hU hX hY hb he hk hL
  obtain ⟨hq',hc',l,hl,hl'⟩ := h
  have hpair := IsCIRPureCurrent.center_pair (j : ℝ) hν hr a (q 0 t) (c 0 t) (E 0 t)
    W[z,0,t] W[z,1,t] b e k l U (F[f] t) ht (hb.and (he.and (hk.and hl))) hu.1 hu.2 hU hX
  exact (congrArg R[L] hpair).trans
    (cirLocalDivergencePair_constant hν hr (j : ℝ) ξ b e k l L hc' hq' hk hl' hL U hY)

end DufetelleMath.MathematicalFinance
