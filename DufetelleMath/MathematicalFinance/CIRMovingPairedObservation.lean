/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMatchedProfiles
import DufetelleMath.MathematicalFinance.CIRPairedObservationLinear
import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear

/-! Reconstruct the scalar jet of a two-weight conjugated state using a time-dependent test against the original gamma law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))
variable (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule
set_option backward.isDefEq.respectTransparency false
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u
local notation "Pair[" j "]" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "path[" h "]" => cirMovingGammaPath α hd ha h

noncomputable def cirMovingPairedRead (n : ℕ) (g : C(Θ,H)) (j : ℤ) (t : Θ)
    (k : Fin (n+1+1)) (u : X[n]) : W[j] :=
  Pair[j] (g t) ((Z[n,j,k,u.val.1]).val.1 t)

def HasCIRMovingPairedRealization (n : ℕ) (g : C(Θ,H)) (b bx : Lp H ⊤ τ) : Prop :=
  ∀ u : X[n],
    let B := cirPairedEnergyJetNorm hν hr hT.le n u
    ∃ U, cirScalarTimeJetNorm (s := n+1) hT.le U ≤
      max (‖g‖ * B) (((n+1 : ℕ)+2 : ℝ) * (max ‖b‖ ‖bx‖ * B)) ∧
      ∀ j t (k : Fin (n+1+1)), ((U.val j).val.1 t).val k =
        cirVariableGammaMomentTrace hν hr (j:ℝ) false g (Z[n,j,k,u.val.1]).val.1 t

theorem exists_cirMovingPairedObservation (n : ℕ) (g : C(Θ,H)) (b bx : Lp H ⊤ τ)
    (hg : (fun t => g (pt t)) =ᵐ[τ] b)
    (hs : ∀ᵐ t ∂τ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ b t =ᵐ[γ] f)
    (hm : ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y) :
    HasCIRMovingPairedRealization hT hν hr n g b bx := by
  intro u B
  have hn (j : ℤ) (k : Fin (n+1+1)) :=
    (norm_cirEnergyJetCoord_le hν hr hT.le false (n+1) u.val.1 j k).trans
      (le_max_left _ (cirEnergyJetNorm hν hr hT.le true n u.val.2))
  have hb : 0 ≤ B := (norm_nonneg _).trans (hn 0 0)
  exact exists_cirUniformVariableTimeEnergyGammaMoment hν hr hT false (n+1) g b bx hg hs hm
    (fun j k => Z[n,j,k,u.val.1]) hb hn
    (cirWeakEnergyJet_localWeakTests hν hr hT.le false (n+1) u.val.1)
    (cirUniformTimeEnergyFamily_pivot_changeCenter hν hr hT.le false (u.val.1.val.val 0))

end DufetelleMath.MathematicalFinance
