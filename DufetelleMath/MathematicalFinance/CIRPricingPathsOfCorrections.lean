/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPricingEvolution
import DufetelleMath.MathematicalFinance.CIRPricingDateRegularity
import DufetelleMath.MathematicalFinance.CIRPerturbedPathFamily

/-! Path prices for a fixed pair of analytic correction directions. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
    {s : ℕ} (hT : 0 < T) (hs : 2 ≤ s)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
    [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "Param" => (Factor × Pair)
local notation "W" => (Θ → ℝ → ℝ)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Space" => cirPricingFieldSpace hT.le s
local notation "Eval" => scalarPriceRepresentative hT.le hs
local notation "obs[" w "," y "]" => (fun z : Θ × ℝ => Eval (w y) z.1 z.2)
local notation "Vert[" e "]" => ((ContinuousLinearMap.fst ℝ Factor Pair).comp e)
local notation "Joint" => IsCIRPerturbedTimeForm hT.le hs hν hr ξ 0
local notation "b₀[" a "]" => (ξ * Real.sqrt (a * rate / ν))
local notation "cl" => clampTimeInterval hT.le
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) 0
local notation "Step" => IsCIRFormStep ν rate 0
local notation "J[" a "," q "," r "," c "," w "," p "," m "," n "," e "]" =>
  cirPricingFormFamily hT hs hν hr ξ a q r c w p m n e

local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "jet[" q "]" => (fun t : Θ => q 0 t.val)

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "Law" => IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ
local notation "Price" => HasCIRPerturbedPathPriceAdjoint (ν := ν) (rate := rate) hT
local notation "field[" w "]" => fun y => cirPricingObservedField hT hs (w y)

omit iF in
theorem cirPricingObservedField_bounded (w : Space) :
    IsCIRBoundedMultiplier (cirPricingObservedField hT hs w) :=
  isCIRBoundedMultiplier_scalarJet hT hs w

omit iF in
theorem cirPricingCovariance_bounded {c : B} {n : ℕ} {C : ℝ}
    (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (n+2) C) :
    IsCIRBoundedMultiplier (fun z : State => c 0 z.1 z.2) := by
  refine ⟨(hc volume).measurable 0 (Nat.zero_le _),C,(hc volume).nonneg,fun z => ?_⟩
  have hb := (hc (Measure.dirac z.1)).bound
  rw [ae_dirac_eq,Filter.eventually_pure] at hb
  exact (Real.norm_eq_abs _).trans_le (hb 0 (Nat.zero_le _) z.2)

/-- The equation and all path expectations use the original factor
and joint directions, even when the reference covariance vanishes. -/
theorem cirPricingPathsOfCorrections (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) (w p : D → Space) (m n : D → Pair)
    (href : HasCIRPricingReference ν rate Q jet[q] jet[c] r (id : Θ → Θ))
    {l : ℕ} {C : ℝ} (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C)
    (h : ∀ᶠ y in 𝓝 0, IsCIRJointCorrectionProfile (e y) (m y) (n y) ∧
      Uni (J[a,jet[q],r,(c 0),w,p,m,n,e]) y) :
    ∃ R : D → Measure Traj, ∀ᶠ y in 𝓝 0,
      Law a Q (c 0) (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y))
        (e y) (J[a,jet[q],r,(c 0),w,p,m,n,e] y) (R y) ∧
      Price Q (J[a,jet[q],r,(c 0),w,p,m,n,e]) R y := by
  refine cirPerturbedPathFamily hν hr hT ξ a Q (c 0) field[w] field[p] (⇑e)
    (J[a,jet[q],r,(c 0),w,p,m,n,e]) href.regular (cirPricingCovariance_bounded hc)
    (fun y => cirPricingObservedField_bounded hT hs (w y))
    (fun y => cirPricingObservedField_bounded hT hs (p y)) ?_
  refine h.mono fun y hy => ⟨hy.2,?_⟩
  exact @cirPhysicalPerturbedEvolution T D iG iS s hT hs ν rate hν hr ξ iF
    a jet[q] r (c 0) Q w p m n e y hy.1 hy.2 href
    (fun i => cirPricingCovariance_contDiff hc i.val)

end DufetelleMath.MathematicalFinance
