/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank
import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalEvolution

/-! Lift a complete light CIR solution, including its nonzero scalar marginal, to the heavy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirBochnerRankAgreementGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerRankAgreementGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" b "]" => (Lp B[b] ⊤ τ : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate μ[b] 0
local notation "J[" b "]" => hilbertPivotMass S[b]
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "Yt[" b "]" => (Lp Y[b] 2 τ : Type)
local notation "U[" b "]" => (Lp V[b] 2 τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)

/-- The projected physical rank corrections agree on the same pair of divided tests. -/
theorem cirFullProjectedBochnerRank_weight_agreement
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (a₁ b₁ c₁ L₁ σ₁ : W[true]) (u : U[false])
    (hCoef : ∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t)) (v : cirInteriorTests) :
    let R₀ := cirFullLightProjectedBochnerRank hν hr j ξ a₀ b₀ c₀ L₀ q₀
    let M := lpTopOperatorFamily (X := V[false]) («Y» := Y[false]) τ 2
    let r₀ := (M R₀) u
    let R₁ := cirFullHeavyProjectedBochnerLoad hν hr j a₁ b₁ c₁ L₁ σ₁ u
    ∀ᵐ t ∂τ, r₀ t (cirInteriorTestOnGraph ν rate μ[false] v) =
      R₁ t (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) := by
  intro R₀ M r₀ R₁
  let v₀ := cirInteriorTestOnGraph ν rate μ[false] v
  let v₁ := cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)
  filter_upwards [hCoef,lpTopOperatorFamily_ae R₀ u,
    cirFullLightProjectedBochnerRank_ae hν hr j ξ a₀ b₀ c₀ L₀ q₀,
    cirFullHeavyProjectedBochnerLoad_ae hν hr j a₁ b₁ c₁ L₁ σ₁ u] with t h hr₀ hR₀ hR₁
  have hh := cirFullProjectedRankSource_weight_agreement hν hr j (a₀ t) (b₀ t) (c₀ t) (L₀ t)
    (a₁ t) (b₁ t) (c₁ t) (L₁ t) h.1 h.2.1 h.2.2.1 h.2.2.2 (u t) v
  have h₀ : r₀ t = R₀ t (u t) := hr₀
  have hR : R₀ t = cirFullLightProjectedRankSource hν hr j (a₀ t) (b₀ t) (c₀ t) (L₀ t) := hR₀
  have h₁ : R₁ t = cirFullHeavyProjectedRankSource hν hr j (a₁ t) (b₁ t) (c₁ t) (L₁ t) (u t) := hR₁
  change r₀ t v₀ = R₁ t v₁
  exact (congrArg (fun l : Y[false] => l v₀) h₀).trans
    ((congrArg (fun f : V[false] →L[ℝ] Y[false] => f (u t) v₀) hR).trans
      (hh.symm.trans ((congrArg (fun l : Y[true] => l v₁) h₁).symm)))

end DufetelleMath.MathematicalFinance
