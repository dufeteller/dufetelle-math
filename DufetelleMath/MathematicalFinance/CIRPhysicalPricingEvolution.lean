/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeFormIdentification
import DufetelleMath.MathematicalFinance.CIRPerturbedPricingEvolution

/-! Signed evolution for exactly the coefficients read by a marked adjoint. -/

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

/-- Every realization of the marked form and of its covariance profile
determines a unique positive evolution with the physical generator. -/
theorem cirPhysicalPerturbedEvolution (a : ℝ) (q r : W) (c Q : Path)
    (w p : D → Space) (m n : D → Pair) (e : D →L[ℝ] Param) (y : D)
    (hm : IsCIRJointCorrectionProfile (e y) (m y) (n y))
    (h : Uni (J[a,q,r,c,w,p,m,n,e]) y)
    (href : HasCIRPricingReference ν rate Q q (fun i => c i.val) r (id : Θ → Θ))
    (hc : ∀ i : Θ, ContDiff ℝ 1 (c i.val)) :
    ∃ Z : ℝ → ℝ → Op,
      (∀ s t, s ≤ t → Step (fun u => J[a,q,r,c,w,p,m,n,e] y (cl u)) s t (Z s t)) ∧
      (∀ s t A, Step (fun u => J[a,q,r,c,w,p,m,n,e] y (cl u)) s t A → A = Z s t) ∧
      IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y)) (e y) Z := by
  refine href.elim fun f h₀ => h₀.elim fun g hg => ?_
  have hprof := @cirPerturbedTimeForm_profile T D iG iS s hT hs ν rate hν hr ξ iF
    a q r c f g w p m n e y hm hg.2.1 hc
    (fun i => (hg.2.2 i).2.1) (fun i => (hg.2.2 i).2.2)
  exact @HasCIRUniqueFormAdjoint.perturbedEvolution ν rate T hν hr hT iF s D iG iS
    a ξ Q c f g (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y)) (e y) y (J[a,q,r,c,w,p,m,n,e]) h hg.1 hprof

end DufetelleMath.MathematicalFinance
