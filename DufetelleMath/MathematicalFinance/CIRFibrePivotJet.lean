/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibrePivotTimeInverse
import DufetelleMath.MathematicalFinance.CIRFibrePivotWeakTest

/-! Reconstruction of uniform weak price jets in the physical price-factor pivots. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "F[" j "," w "]" => (Lp H[w] 2 ω[j] : Type)
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

variable {τ : Measure ℝ}
variable (heavy : Bool) {n : ℕ} {B : ℝ}
local notation "L[" j "," w "]" => cirFibrePivotTimeInverse (τ := τ) hν hr (j : ℝ) w
local notation "X[" b "]" => (∀ i : ℤ, ℕ → Lp F[(i : ℝ),b] 2 τ)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)

/-- A scalar component of a normalized physical flux jet. The test condition
concerns every compactly supported smooth profile of price and factor. -/
structure IsCIRPivotJet (ν rate : ℝ) (heavy : Bool)
    (u : ∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) heavy)) 2 τ)
    (n : ℕ) (B : ℝ) : Prop where
  bound : ∀ (i : ℤ) (d : ℕ), d ≤ n → ‖u i d‖ ≤ B
  centers : ∀ (i j : ℤ) (d : ℕ), d ≤ n → ∀ᵐ t ∂τ,
    u i d t =ᵐ[cirEnergyMeasure ν rate (i : ℝ) heavy] u j d t
  tests : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d < n,
    cirFluxHasWeakPriceDerivative (i : ℝ) heavy (u i d t) (u i (d+1) t)

/-- Uncurrying a price jet coordinate by coordinate. -/
noncomputable def cirFibrePivotJet (v : X[heavy]) : Y[heavy] :=
  fun i d => L[i,heavy] (v i d)

local notation "Z[" b "," v "]" => cirFibrePivotJet hν hr b v

/-- All weak fibre coordinates lift to physical joint pivots at no cost in the
uniform budget and with all interior weak identities at common dates. -/
theorem isCIRPivotJet_of_fibres
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
    {v : X[heavy]} (hv : IsCIRFibreJet v n B) :
    IsCIRPivotJet ν rate heavy Z[heavy,v] n B := by
  constructor
  · intro i d hd
    exact (norm_cirFibrePivotTimeInverse hν hr _ heavy (v i d)).trans_le (hv.bound i d hd)
  · intro i j d hd
    exact cirFibrePivotTimeInverse_center_ae hν hr _ _ heavy _ _ (hv.centers i j d hd)
  · intro i
    have e (d : ℕ) := cirFibrePivotTimeInverse_section_ae hν hr (i : ℝ) heavy (v i d)
    filter_upwards [hv.tests i,ae_all_iff.mpr e] with t ht he
    intro d hd
    apply cirFluxHasWeakPriceDerivative_of_fibreWeakTests hν hr (i : ℝ) heavy
    have h (k : ℕ) : S[(i : ℝ),heavy] (Z[heavy,v] i k t) = v i k t := he k
    rw [h (d+1),h d]
    exact ht d hd

/-- Compatibility at a shared order of two physical jets. -/
theorem cirFibrePivotJet_restrictHeavy_ae {f : X[false]} {g : X[true]}
    (he : ∀ᵐ t ∂τ, ∀ i : ℤ, ∀ d ≤ n, R ∘ g i d t =ᵐ[volume] f i d t) :
    ∀ (i : ℤ) (d : ℕ), d ≤ n → ∀ᵐ t ∂τ,
      Z[false,f] i d t =ᵐ[μ[(i : ℝ),false]] Z[true,g] i d t :=
  fun i d hd => cirFibrePivotTimeInverse_restrictHeavy_ae hν hr (i : ℝ) _ _
    (he.mono fun _ ht => ht i d hd)

end DufetelleMath.MathematicalFinance
