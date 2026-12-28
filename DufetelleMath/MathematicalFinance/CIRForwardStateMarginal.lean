/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardState
import DufetelleMath.MathematicalFinance.CIRPriceForwardEquation

/-! The price marginal of the forward state sees the prescribed market variance. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark" => CIRWeakMarket T (n+1)
local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)
local notation "Law[" p "," x "]" => cirPhysicalStateLaw hν hr hT n p x

/-- The two scalar multipliers have uniform bounds, including in the
noncentered case. The jet bounds need only hold at almost every time. -/
theorem cirForwardState_coefficient_bounds (hs : 2 ≤ n+1) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (h : Mark) (m k w y : Z)
    (he : IsCIRRelativeCalibration (cirWeakMarketValue h) Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y]) :
    ∀ᵐ t ∂τ, Continuous (fun z => a * (1 + Rep[hs,w,t] z)) ∧
      Continuous (fun z => c 0 t z * (1 + Rep[hs,y,t] z)) ∧
      ∀ z, |a * (1 + Rep[hs,w,t] z)| ≤ |a| * (9/2) ∧
        |c 0 t z * (1 + Rep[hs,y,t] z)| ≤ C * 3 := by
  refine (cirLightJetFacts hq hc).mono fun t ht => ?_
  refine ⟨continuous_const.mul (continuous_const.add (Rep[hs,w,t]).continuous),
    ht.2.1.continuous.mul (continuous_const.add (Rep[hs,y,t]).continuous),?_⟩
  intro z
  have hb := he.multiplier_bounds (clampTimeInterval hT.le t,z)
  rw [abs_mul,abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _),
    mul_le_mul (ht.2.2.1 z).2.1 hb.2 (abs_nonneg _) hc.nonneg⟩

/-- Scalar Fokker–Planck for the market input itself and the price
projection of the same physical law that solves the joint equation. -/
theorem HasCIRForwardState.marginal (hs : 2 ≤ n+1) (ξ : ℝ) (p : ℝ → ℝ → ℝ)
    {Q C : ℝ} (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (h : Mark) (x : X) (hf : HasCIRForwardState hν hr hT n a c hs ξ p h x) :
    IsCIRPriceForwardEquation hT a (cirWeakMarketValue h)
      (fun t => (Law[p,x] t).map Prod.fst) := by
  refine hf.2.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun w h₃ => h₃.elim fun y hy => ?_
  have hb := cirForwardState_coefficient_bounds hT n a q c hs hq hc h m k w y hy.1.2.2.1
  refine IsCIRPhysicalForwardEquation.marginal hT (A := fun t z => a * (1 + Rep[hs,w,t] z))
    (C := fun t z => c 0 t z * (1 + Rep[hs,y,t] z)) (ν := ν) (rate := rate) (ξ := ξ)
    hy.2 hf.1 hb p (cirWeakMarketValue h) Eval[hs,m] Eval[hs,w] ?_ (fun _ _ => rfl) hy.1.2.2.2.2
  exact fun t => (weakMarketRepresentative (n+1+1) 0 (h t)).continuous

end DufetelleMath.MathematicalFinance
