/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPathPriceAdjoint
import DufetelleMath.MathematicalFinance.CIRPricingReference

/-! One family of perturbed path laws for all products of marks and all nearby parameters. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT.le

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Δ[" d "," i "]" => ((d (Fin.succ i) : Θ).val - (d (Fin.castSucc i) : Θ).val)
local notation "shift[" d "," i "]" => fun u : ℝ => cl ((d (Fin.castSucc i) : Θ).val + u)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {k : ℕ}
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "Pred" => (D → Θ → Y → Prop)
local notation "Step[" F "," y "]" => IsCIRFormStep ν rate 0 (fun u => F y (cl u))

local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) 0
local notation "Ref" => IsCIRRegularReference ν rate T
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Law" => IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ
local notation "Price" => HasCIRPerturbedPathPriceAdjoint (ν := ν) (rate := rate) hT

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)] in
theorem HasCIRPricingReference.regular {Q : Path} {q c r : Θ → ℝ → ℝ}
    (h : HasCIRPricingReference ν rate Q q c r (id : Θ → Θ)) :
    IsCIRRegularReference ν rate T Q := by
  obtain ⟨f,g,hb,hm,_⟩ := h
  have he (t : Θ) : (fun x => Q t.val x / cirPriceBandWeight 0 x) = f t.val :=
    (funext (hb t.val t.prop).2).symm
  obtain ⟨B,_,hB,_⟩ := hm.2.2.2.2
  refine ⟨fun t => (hb t.val t.prop).1,fun t => ?_,fun x => ?_,
    max 0 B,le_max_left _ _,fun t x => ?_⟩
  · rw [he t]
    exact (hm.1 t.val t.prop).continuous
  · have hx : (fun t : Θ => Q t.val x / cirPriceBandWeight 0 x) = fun t => f t.val x :=
      funext fun t => congrFun (he t) x
    rw [hx]
    exact continuousOn_iff_continuous_domRestrict.mp (hm.2.1 x)
  · rw [← (hb t.val t.prop).2 x]
    exact (hB t.val t.prop x).1.trans (le_max_right _ _)

include hν hr in
/-- The probability law is chosen before the schedule and before the marks.
On a neighborhood of zero the same family realizes the unique step operators
and gives the analytic path price and its quadratic error at every base point. -/
theorem cirPerturbedPathFamily (a : ℝ) (Q c : Path)
    (w p : D → Θ × ℝ → ℝ) (u : D → Param) (F : Pred)
    (hq : Ref Q) (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : ∀ y, IsCIRBoundedMultiplier (w y)) (hp : ∀ y, IsCIRBoundedMultiplier (p y))
    (h : ∀ᶠ y in 𝓝 0, Uni F y ∧
      ∃ Z : ℝ → ℝ → Op,
        (∀ s t, s ≤ t → Step[F,y] s t (Z s t)) ∧
        (∀ s t A, Step[F,y] s t A → A = Z s t) ∧
        IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c (w y) (p y) (u y) Z) :
    ∃ R : D → Measure Traj, ∀ᶠ y in 𝓝 0,
      Law a Q c (w y) (p y) (u y) (F y) (R y) ∧ Price Q F R y := by
  let R (y : D) := Classical.epsilon (Law a Q c (w y) (p y) (u y) (F y))
  have hl : ∀ᶠ y in 𝓝 0, Law a Q c (w y) (p y) (u y) (F y) (R y) := by
    refine h.mono fun y hy => ?_
    obtain ⟨Z,hZ,hu,he⟩ := hy.2
    exact Classical.epsilon_spec (he.realization hν hr hT ξ hZ hu hq hc (hw y) (hp y))
  refine ⟨R, (h.and (hl.and hl.eventually_nhds)).mono fun y hy => ⟨hy.2.1,?_⟩⟩
  exact HasCIRFormAdjoint.perturbedPathPrice hν hr hT ξ hy.1.1.1 hq hy.2.2

end DufetelleMath.MathematicalFinance
