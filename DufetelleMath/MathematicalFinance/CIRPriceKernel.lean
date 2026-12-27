/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2KernelFlow
import DufetelleMath.MathematicalFinance.CIRPricingOperators
import DufetelleMath.MathematicalFinance.CIRLightTerminal

/-! Markov realization of the light evolution on the physical price and CIR state space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

variable {ν rate T T₀ ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "State" => (ℝ × ℝ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

variable {Q A C : Path}

include hν hr in
/-- Simultaneous realization of all the positive evolutions by a transition
family on the original state space. For each triple of dates the composition
identity holds off a null set of the starting physical reference. -/
theorem IsCIRPricingEvolution.transitionKernels {Z : ℝ → ℝ → Op} (hq : IsCIRRegularReference ν rate T Q)
    (h : IsCIRPricingEvolution T ξ Q A C Z) :
    ∃ K : Θ → Θ → Kernel State State,
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K := by
  have hf := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  have hp (t : Θ) : IsProbabilityMeasure law[Q,t] := (hq.1 t).2.2
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  have hL (t : Θ) : ∃ L : H →L[ℝ] ℝ, ∀ v : H, Integrable (fun z => v z) law[Q,t] ∧
      L v = ∫ z, v z ∂law[Q,t] := by
    have ht := IsCIRRegularReference.lightTerminal hν hr hq
    let P (j : ℝ) :=
      ∃ L : Lp ℝ 2 (cirEnergyMeasure ν rate j false) →L[ℝ] ℝ,
      ∀ v : Lp ℝ 2 (cirEnergyMeasure ν rate j false), Integrable (fun z => v z) law[Q,t] ∧
        L v = ∫ z, v z ∂law[Q,t]
    refine (congrArg P (Int.cast_zero (R := ℝ))).mp ?_
    have he := ht.choose_spec.choose_spec.2.2 t
    exact ⟨he.choose,he.choose_spec.2⟩
  exact exists_L2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val)
    hac hL (fun s t hst => h.1 s.val t.val hst)
    (fun s => h.2.1 s.val) (fun s t u hst htu => h.2.2.1 _ _ _ hst htu)
    (fun s t hst v => (h.2.2.2 s.val t.val s.property.1 hst t.property.2 v).2.1)

/-- The selected kernels realize the very same interval steps that price the marks. -/
theorem HasCIRPricingOperators.transitionKernels (hT : 0 ≤ T)
    {a : ℝ} {q c r : I₀ → ℝ → ℝ} {ι : Θ → I₀} {w p : Θ → ℝ → ℝ}
    (hq : IsCIRRegularReference ν rate T Q)
    (h : HasCIRPricingOperators hν hr hT ξ a Q q c r ι w p) :
    let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
    let cl := clampTimeInterval hT
    ∃ (Z : ℝ → ℝ → Op) (K : Θ → Θ → Kernel State State),
      (∀ s t, s ≤ t → IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
        (fun t => w (cl t)) (fun t => deriv (w (cl t))) (fun t => p (cl t)) s t (Z s t)) ∧
      IsCIRPricingEvolution T ξ Q (fun t x => a*(1+w (cl t) x))
        (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) Z ∧
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K := by
  intro inst cl
  obtain ⟨Z,hZ⟩ := h
  have hk := IsCIRPricingEvolution.transitionKernels hν hr hq hZ.2
  exact ⟨Z,hk.choose,hZ.1,hZ.2,hk.choose_spec⟩

end DufetelleMath.MathematicalFinance
