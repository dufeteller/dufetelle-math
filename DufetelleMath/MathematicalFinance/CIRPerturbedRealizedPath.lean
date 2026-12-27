/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRealizedPath
import DufetelleMath.MathematicalFinance.CIRPerturbedContinuousPhysicalLaw

/-! Signed products evaluated under the path law of the physical market. -/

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
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT.le

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {k : ℕ} [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "Step[" F "]" => IsCIRFormStep ν rate 0 (fun u => F (cl u))

/-- The probability realizes the actual marked generator and the unique
interval operators of the chosen form. No uniqueness among arbitrary laws
with the same one-date generator is included. -/
def IsCIRPerturbedRealizedPath (a : ℝ) (Q c : Path)
    (w p : Θ × ℝ → ℝ) (u : Param) (F : Θ → Y → Prop) (R : Measure Traj) : Prop :=
  ∃ Z : ℝ → ℝ → Op,
    (∀ s t, s ≤ t → Step[F] s t (Z s t)) ∧
    (∀ s t A, Step[F] s t A → A = Z s t) ∧
    IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c w p u Z ∧
    ∃ K : Θ → Θ → Kernel State State,
      let P := R.map (fun f : Traj => (f : Θ → State))
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure R ∧
      HasTransitionLaw (fun t => K start t ∘ₘ law[Q,start]) K P ∧
      P.map (fun ω => ω start) = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map (fun ω => ω t) ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P ∧
      HasCIRPerturbedHistoryGenerator ν rate a ξ hT.le c w p u P

variable {a : ℝ} {Q c : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
    {u : cirFactorDirections T × cirJointVarianceDirections T k × cirJointVarianceDirections T k}

include hν hr in
theorem IsCIRPerturbedPricingEvolution.realization {F : Θ → Y → Prop} {Z : ℝ → ℝ → Op}
    (h : IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c w p u Z)
    (hs : ∀ s t, s ≤ t → Step[F] s t (Z s t))
    (hu : ∀ s t A, Step[F] s t A → A = Z s t)
    (hq : IsCIRRegularReference ν rate T Q)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp : IsCIRBoundedMultiplier p) :
    ∃ R : Measure Traj, IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ a Q c w p u F R := by
  obtain ⟨K,R,hR⟩ := h.continuousPathLaw hν hr hT hq hc hw hp
  exact ⟨R,Z,hs,hu,h,K,hR⟩

include hν hr in
/-- Each ordered signed product uses the same law, even at repeated dates. -/
theorem IsCIRPerturbedRealizedPath.marked_expectation {F : Θ → Y → Prop} {R : Measure Traj}
    (h : IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ a Q c w p u F R)
    (hq : IsCIRRegularReference ν rate T Q)
    (e : H) (he : ∀ᵐ z ∂μ, e z = 1) {D : Type*} (y : D)
    {n : ℕ} (d : Fin (n+1) → Θ) (hd : Monotone d) (hd₀ : d 0 = start)
    (Z : Fin n → D → Op) (m : Fin n → State → ℝ)
    (hm : ∀ i, Measurable (m i)) {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i)
    (hZ : ∀ i, Step[F] (d i.castSucc).val (d i.succ).val (Z i y)) :
    let M := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    let steps := List.ofFn fun i => (Z i,M i)
    (∫ z, markedLinearPropagation steps y e z ∂law[Q,d (Fin.last n)]) =
      ∫ ω, ∏ i : Fin n, m i (ω (d i.succ)) ∂R := by
  obtain ⟨F₀,_,hF,hE,K,hK,hR,hL,_⟩ := h
  have ha (t : Θ) : start ≤ t := t.prop.1
  have h₀ := IsCIRRegularReference.pivotData hν hr hq
  have hi (t : Θ) (v : H) : Integrable (fun z => v z) law[Q,t] :=
    ((h₀.2.choose_spec.2 t).choose_spec v).1
  have hz (i : Fin n) : Z i y = F₀ (d i.castSucc).val (d i.succ).val :=
    hF _ _ _ (hZ i)
  have hc : Measurable (fun f : Traj => (f : Θ → State)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  intro M steps
  refine (hK.marked_expectation ha hL h₀.1 hi (fun s t hst => hE.1 _ _ hst)
    e he y d hd hd₀ Z M hz m hm hb (fun i v =>
      boundedRealLpMultiplier_ae (hm i).aestronglyMeasurable (hb i) v)).trans ?_
  have hme : Measurable (fun ω : Θ → State => ∏ i : Fin n, m i (ω (d i.succ))) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply _)
  exact integral_map hc.aemeasurable hme.aestronglyMeasurable

end DufetelleMath.MathematicalFinance
