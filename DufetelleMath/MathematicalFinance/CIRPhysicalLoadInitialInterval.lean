/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank

/-! Causal restriction of the two physical loads in the stationary CIR inverse. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirPhysicalLoadIntervalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalLoadIntervalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "W[" s "," b "]" => (Lp B[b] ⊤ τ[s] : Type)
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" s "," b "]" => (Lp (H[b] × H[b]) 2 τ[s] : Type)
local notation "U[" s "]" => (Lp V[false] 2 τ[s] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)

/-- The raw physical load, including the test scores, has the same representative
on an initial interval when the flux and coefficient representatives agree there. -/
theorem cirBochnerTranslatedFluxLoad_ae_initialIntervalRestriction (heavy : Bool)
    [IsLocallyFiniteMeasure μ[heavy]] (htT : t ≤ T) (d : ℝ)
    (L σ : W[T,heavy]) (ℓ s : W[t,heavy]) (f : F[T,heavy]) (g : F[t,heavy])
    (hL : (L : ℝ → B[heavy]) =ᵐ[τ[t]] ℓ) (hσ : (σ : ℝ → B[heavy]) =ᵐ[τ[t]] s)
    (hf : (f : ℝ → H[heavy] × H[heavy]) =ᵐ[τ[t]] g) :
    (cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d : ℝ → Y[heavy])
      =ᵐ[τ[t]] cirBochnerTranslatedFluxLoad hν hr j heavy ℓ s g d := by
  have hμ : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [ae_mono hμ (cirBochnerTranslatedFluxLoad_ae hν hr j heavy L σ f d),
    cirBochnerTranslatedFluxLoad_ae hν hr j heavy ℓ s g d,hL,hσ,hf] with x hT ht hL hσ hf
  have he : cirPhysicalFluxPairSource hν hr j heavy
      (cirPriceShiftTestScore hν hr j d heavy false (L x))
      (cirPriceShiftTestScore hν hr j d heavy true (σ x)) (cirPriceShiftFluxPair hν hr j d heavy (f x)) =
      cirPhysicalFluxPairSource hν hr j heavy
      (cirPriceShiftTestScore hν hr j d heavy false (ℓ x))
      (cirPriceShiftTestScore hν hr j d heavy true (s x)) (cirPriceShiftFluxPair hν hr j d heavy (g x)) := by
    rw [hL,hσ,hf]
  exact hT.trans (he.trans ht.symm)

/-- The projected rank-one load depends only on the light state and coefficient
paths on the initial interval. -/
theorem cirFullHeavyProjectedBochnerLoad_ae_initialIntervalRestriction
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (htT : t ≤ T)
    (a b c L σ : W[T,true]) (a₀ b₀ c₀ ℓ s : W[t,true]) (u : U[T]) (v : U[t])
    (ha : (a : ℝ → B[true]) =ᵐ[τ[t]] a₀) (hb : (b : ℝ → B[true]) =ᵐ[τ[t]] b₀)
    (hc : (c : ℝ → B[true]) =ᵐ[τ[t]] c₀) (hL : (L : ℝ → B[true]) =ᵐ[τ[t]] ℓ)
    (hu : (u : ℝ → V[false]) =ᵐ[τ[t]] v) :
    (cirFullHeavyProjectedBochnerLoad hν hr j a b c L σ u : ℝ → Y[true])
      =ᵐ[τ[t]] cirFullHeavyProjectedBochnerLoad hν hr j a₀ b₀ c₀ ℓ s v := by
  have hμ : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [ae_mono hμ (cirFullHeavyProjectedBochnerLoad_ae hν hr j a b c L σ u),
    cirFullHeavyProjectedBochnerLoad_ae hν hr j a₀ b₀ c₀ ℓ s v,ha,hb,hc,hL,hu] with x hT ht ha hb hc hL hu
  have he : cirFullHeavyProjectedRankSource hν hr j (a x) (b x) (c x) (L x) (u x) =
      cirFullHeavyProjectedRankSource hν hr j (a₀ x) (b₀ x) (c₀ x) (ℓ x) (v x) := by
    rw [ha,hb,hc,hL,hu]
  exact hT.trans (he.trans ht.symm)

end DufetelleMath.MathematicalFinance
