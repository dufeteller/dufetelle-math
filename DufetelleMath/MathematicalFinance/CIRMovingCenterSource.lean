/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedCombination
import DufetelleMath.MathematicalFinance.CIRMovingPureBudget
import DufetelleMath.MathematicalFinance.CIRStationaryCenterPureSource

/-! Square-root time decay of the moving market reference flux. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) {hT : 0 ≤ T}
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {α : C(Icc (0:ℝ) T,ℝ)} {hα : ∀ t, α t ≤ rate/4}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Z[" n "]" => cirScalarBochnerJetDomain hT (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "N[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n
local notation "P[" n "]" => @IsCIRMovingPairedPureSource ν rate T hν hr hT ι₀ ι₁ n α hα
local notation "A" => Real.sqrt cirUniformScalarPriceMass.toReal
local notation "Q" => Real.sqrt T * A

noncomputable def cirMovingCenterBudget (n : ℕ) (M : ℝ) :=
  cirMovingPureSourceBudget hν hr n M * A

omit ι₀ ι₁ in
theorem cirMovingCenterBudget_nonneg (n : ℕ) (M : ℝ) :
    0 ≤ cirMovingCenterBudget hν hr n M :=
  mul_nonneg (cirMovingPureSourceBudget_nonneg hν hr n M) (Real.sqrt_nonneg _)

/-- The reference current is small because its square-time bound vanishes
with the horizon, even though its scalar trace is constantly one. -/
theorem IsCIRScalarCenter.norm_movingPureSource_le (n : ℕ) {z : Z[n]}
    (hz : IsCIRScalarCenter hT (n+1) z) {b c d e : B} {M : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) M) (hc : IsCIRBoundedPriceJet τ c (n+1) M)
    (hd : IsCIRBoundedPriceJet τ d (n+1) M) (he : IsCIRBoundedPriceJet τ e (n+1) M)
    {U : J[n]} (hu : P[n] z z b c d e U) :
    N[n] U ≤ cirMovingCenterBudget hν hr n M * Real.sqrt T := by
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ex := cirMovingPairedPureSource_of_bounds hν hr hT α hα n z z hQ hQ
    hz.norm_bochner_le hz.norm_bochner_le hb.nonneg hb hc hd he
  obtain ⟨V,hV,eV⟩ := ex.exists_bounded
  have eq : U = V := by
    obtain ⟨_,_,_,_,_,eu,_,ef,_,eg⟩ := hu
    obtain ⟨_,_,_,_,_,ev,_,ef',_,eg'⟩ := hV
    refine @cirPairedFluxJet_ext_heavy_zero ν rate T hν hr ι₀ ι₁ n U V (fun j => ?_)
    exact (eu j 0).trans ((congrArg₂ bochnerPair (ef.value_eq ef' j) (eg.value_eq eg' j)).trans
      (ev j 0).symm)
  refine (congrArg N[n] eq).trans_le (eV.trans ((cirMovingPureSourceBound_le hν hr n hb.nonneg hQ hQ).trans ?_))
  rw [max_self,cirMovingCenterBudget,mul_assoc,mul_comm A]

end DufetelleMath.MathematicalFinance
