/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedRankData
import DufetelleMath.MathematicalFinance.CIRRankMomentTrace
import DufetelleMath.MathematicalFinance.CIRPureSourceLinearObservation

/-! The two rank variations in the actual scalar jet coordinates. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

/-- A price identity outside a Lebesgue null set holds in the joint pivot
for any center and either factor weight. -/
theorem cirEnergyMeasure_ae_of_price {p : ℝ → Prop} (ν rate j : ℝ) (heavy : Bool)
    (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, p z.1 := by
  rw [cirEnergyMeasure_eq_withDensity]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  change ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.1
  rw [Measure.volume_eq_prod]
  exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ))).ae h

variable {ν rate T : ℝ} (hT : 0 < T) (n : ℕ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "G" => cirScalarMomentStructure hT n
local notation "R" => @cirRankData Z (G).1 (G).2
local notation "U[" z "]" => cirScalarBochnerJet hT.le (n+1) z

theorem cirRankData_ae (p k : Z) (j : ℤ) (i : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      U[(R p k).1] j i t x = U[k] j i t x - U[p] j i t x ∧
      U[(R p k).2] j i t x = (1/2 : ℝ) * (U[k] j i t x - U[p] j i t x) := by
  have h₁ := cirScalarBochnerJet_linearCombination_ae hT.le (n+1) 1 (-1) k p j i
  have h₂ := cirScalarBochnerJet_linearCombination_ae hT.le (n+1) (1/2) (-(1/2)) k p j i
  filter_upwards [h₁,h₂] with t hu hv
  filter_upwards [hu,hv] with x hx hy
  exact ⟨hx.trans (by ring),hy.trans (by ring)⟩

end DufetelleMath.MathematicalFinance
