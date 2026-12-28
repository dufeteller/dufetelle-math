/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPathOperators
import Foundations.MeasureTheory.SignedExpectation

/-! Signed products evaluated under the path law of the physical market. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

/-- A particular continuous probability law realizing the transition operators.
This property retains the fields used in the generator and all ordered steps. -/
def IsCIRRealizedPath (a : ℝ) (Q : Path) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : Θ → ℝ → ℝ) (R : Measure Traj) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ Z : ℝ → ℝ → Op,
    (∀ s t, s ≤ t → IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
      (fun t => w (cl t)) (fun t => deriv (w (cl t))) (fun t => p (cl t)) s t (Z s t)) ∧
    IsCIRPricingEvolution T ξ Q (fun t x => a*(1+w (cl t) x))
      (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) Z ∧
    ∃ K : Θ → Θ → Kernel State State,
      let P := R.map (fun f : Traj => (f : Θ → State))
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure R ∧
      HasTransitionLaw (fun t => K start t ∘ₘ law[Q,start]) K P ∧
      P.map (fun ω => ω start) = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map (fun ω => ω t) ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P ∧
      HasCIRHistoryGenerator ν rate ξ hT (fun t x => a*(1+w (cl t) x))
        (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) P

variable {a : ℝ} {Q : ℝ → ℝ → ℝ} {q c r : Icc (0:ℝ) T₀ → ℝ → ℝ}
    {ι : Icc (0:ℝ) T → Icc (0:ℝ) T₀} {w p : Icc (0:ℝ) T → ℝ → ℝ}

theorem HasCIRPathOperators.realization
    (h : HasCIRPathOperators hν hr hT ξ a Q q c r ι w p) :
    ∃ R : Measure Traj, IsCIRRealizedPath hν hr hT ξ a Q q c r ι w p R := by
  obtain ⟨Z,hZ,he,K,R,hp⟩ := h
  exact ⟨R,Z,hZ,he,K,hp⟩

include hν hr in
/-- The unit density and the physical integration functionals on the pivot at zero. -/
theorem IsCIRRegularReference.pivotData (hq : IsCIRRegularReference ν rate T Q) :
    (∀ t : Θ, law[Q,t] ≪ μ) ∧
    ∃ e : H, (∀ᵐ z ∂μ, e z = 1) ∧ ∀ t : Θ, ∃ L : H →L[ℝ] ℝ, ∀ v : H,
      Integrable (fun z => v z) law[Q,t] ∧ L v = ∫ z, v z ∂law[Q,t] := by
  constructor
  · intro t
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  let G (j : ℝ) :=
    ∃ e : Lp ℝ 2 (cirEnergyMeasure ν rate j false), (∀ᵐ z ∂cirEnergyMeasure ν rate j false, e z = 1) ∧
      ∀ t : Θ, ∃ L : Lp ℝ 2 (cirEnergyMeasure ν rate j false) →L[ℝ] ℝ,
      ∀ v : Lp ℝ 2 (cirEnergyMeasure ν rate j false), Integrable (fun z => v z) law[Q,t] ∧
        L v = ∫ z, v z ∂law[Q,t]
  refine (congrArg G (Int.cast_zero (R := ℝ))).mp ?_
  obtain ⟨e,_,he,_,hl⟩ := IsCIRRegularReference.lightTerminal hν hr hq
  exact ⟨e,he,fun t => ⟨(hl t).choose,(hl t).choose_spec.2⟩⟩

local notation "Step" => IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
  (fun t => w (cl t)) (fun t => deriv (w (cl t))) (fun t => p (cl t))

/-- The equality holds for all chosen interval operators solving the variational
steps, all signed bounded marks, and any realization of the same pricing family. -/
theorem IsCIRRealizedPath.marked_expectation {R : Measure Traj}
    (h : IsCIRRealizedPath hν hr hT ξ a Q q c r ι w p R)
    (hq : IsCIRRegularReference ν rate T Q)
    (e : H) (he : ∀ᵐ z ∂μ, e z = 1) {D : Type*} (y : D)
    {n : ℕ} (d : Fin (n+1) → Θ) (hd : Monotone d) (hd₀ : d 0 = start)
    (Z : Fin n → D → Op) (m : Fin n → State → ℝ)
    (hm : ∀ i, Measurable (m i)) {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i)
    (hZ : let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
          ∀ i, Step (d i.castSucc).val (d i.succ).val (Z i y)) :
    let M := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    let steps := List.ofFn fun i => (Z i,M i)
    (∫ z, markedLinearPropagation steps y e z ∂law[Q,d (Fin.last n)]) =
      ∫ ω, ∏ i : Fin n, m i (ω (d i.succ)) ∂R := by
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  obtain ⟨F,hF,hE,K,hK,hR,hL,_⟩ := h
  have ha (t : Θ) : start ≤ t := t.prop.1
  have h₀ := IsCIRRegularReference.pivotData hν hr hq
  have hi (t : Θ) (v : H) : Integrable (fun z => v z) law[Q,t] :=
    ((h₀.2.choose_spec.2 t).choose_spec v).1
  have hz (i : Fin n) : Z i y = F (d i.castSucc).val (d i.succ).val :=
    IsCIRBandStep.unique hν hr ξ 0 (hZ i) (hF _ _ (hd (Fin.castSucc_le_succ i)))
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
