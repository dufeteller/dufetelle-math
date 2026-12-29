/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly
import DufetelleMath.MathematicalFinance.CIRMovingPurePivotSource
import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! The pure currents in the flux space of the moving inverse with an interval independent bound. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "W[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "G[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n
variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
local notation "L[" w "]" => ‖cirMovingRootFibre hν hr w le_rfl‖
local notation "P₀[" w "]" => ‖cirMovingRootFibrePath hν hr α hα w‖
local notation "N[" k "," z "]" => cirScalarTimeJetNorm (s := k) hT z

/-- Scalar contributions to the two normalized fluxes. -/
def HasCIRMovingPairedPureSource (n : ℕ) (z p : cirScalarBochnerJetDomain hT (n+1))
    (b c d e : ℕ → ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ (U : W[n]) (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]), cirPairedFluxJetNorm hν hr n U ≤ K ∧
    G[false,n+1] U.val.1 f₀ g₀ ∧ G[true,n] U.val.2 f₁ g₁ ∧
    IsCIRMovingPurePivotSource hν hr hT α hα false (n+1) z b c f₀ ∧ IsCIRMovingPurePivotSource hν hr hT α hα true (n+1) z b c f₁ ∧
    IsCIRMovingPurePivotSource hν hr hT α hα false (n+1) p d e g₀ ∧ IsCIRMovingPurePivotSource hν hr hT α hα true (n+1) p d e g₁

noncomputable def cirMovingPureSourceBound (n : ℕ) (M z p : ℝ) :=
  max (cirFirstOrderFibreBudget (n+1) M M (L[false]*z) +
         cirFirstOrderFibreBudget (n+1) M M (L[false]*p))
      (cirFirstOrderFibreBudget n M M (L[true]*z) + cirFirstOrderFibreBudget n M M (L[true]*p))

private theorem firstOrderBound_mono (n : ℕ) {M A B C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (h : A ≤ B) :
    cirFirstOrderFibreBudget n M M (A*C) ≤ cirFirstOrderFibreBudget n M M (B*C) := by
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hC) hM)
    (show 0 ≤ (2:ℝ)^n by positivity)
  exact add_le_add he he

/-- Two scalar square-time estimates suffice for the bound on the physical fluxes. -/
theorem cirMovingPairedPureSource_of_bounds (n : ℕ) (z p : cirScalarBochnerJetDomain hT (n+1))
    {Z P : ℝ} (hz : 0 ≤ Z) (hp : 0 ≤ P)
    (ez : HasCIRMovingScalarTimeBound hT (n+1) z Z)
    (ep : HasCIRMovingScalarTimeBound hT (n+1) p P)
    {b c d e : ℕ → ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : IsCIRBoundedPriceJet τ b (n+1) M) (hc : IsCIRBoundedPriceJet τ c (n+1) M)
    (hd : IsCIRBoundedPriceJet τ d (n+1) M) (he : IsCIRBoundedPriceJet τ e (n+1) M) :
    HasCIRMovingPairedPureSource hν hr hT α hα n z p b c d e
      (cirMovingPureSourceBound hν hr n M Z P) := by
  obtain ⟨f₀,f₁,hf,ef,ef'⟩ := exists_cirMovingPurePivotSource_of_bound hν hr hT α hα n z ez hb hc
  obtain ⟨g₀,g₁,hg,eg,eg'⟩ := exists_cirMovingPurePivotSource_of_bound hν hr hT α hα n p ep hd he
  obtain ⟨U,hU,ex,ey⟩ := exists_cirPairedFluxJet_of_pivots hν hr n hf hg
  refine ⟨U,f₀,g₀,f₁,g₁,hU.trans ?_,ex,ey,ef,ef',eg,eg'⟩
  have hn := norm_cirMovingRootFibrePath_le hν hr α hα
  exact max_le_max
    (add_le_add (firstOrderBound_mono _ hM hz (hn false)) (firstOrderBound_mono _ hM hp (hn false)))
    (add_le_add (firstOrderBound_mono _ hM hz (hn true)) (firstOrderBound_mono _ hM hp (hn true)))

def HasCIRMovingPureEstimate (n : ℕ) (z p : cirScalarBochnerJetDomain hT (n+1))
    (b c d e : ℕ → ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
    HasCIRMovingPairedPureSource hν hr hT α hα n z p b c d e
      (cirMovingPureSourceBound hν hr n M N[n+1,z] N[n+1,p])

theorem cirMovingPairedPureSource (n : ℕ) (z p : cirScalarBochnerJetDomain hT (n+1))
    {b c d e : ℕ → ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : IsCIRBoundedPriceJet τ b (n+1) M) (hc : IsCIRBoundedPriceJet τ c (n+1) M)
    (hd : IsCIRBoundedPriceJet τ d (n+1) M) (he : IsCIRBoundedPriceJet τ e (n+1) M) :
    HasCIRMovingPureEstimate hν hr hT α hα n z p b c d e M := by
  have hz : 0 ≤ N[n+1,z] := (norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT (n+1) z 0 0 (Nat.zero_le _))
  have hp : 0 ≤ N[n+1,p] := (norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT (n+1) p 0 0 (Nat.zero_le _))
  exact cirMovingPairedPureSource_of_bounds hν hr hT α hα n z p hz hp
    (norm_cirScalarBochnerJet_le hT (n+1) z) (norm_cirScalarBochnerJet_le hT (n+1) p)
    hM hb hc hd he

end DufetelleMath.MathematicalFinance
