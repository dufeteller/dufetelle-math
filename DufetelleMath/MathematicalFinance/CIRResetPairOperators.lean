/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveBandStep

/-! Common analytic interval operators for all reset payoff layers. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
  {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

include hν hr in
private theorem analytic_terminal_of_local {t : ℝ} (ht : 0 ≤ t)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    {y₀ : D} (X : D → B[t]) (ha : AnalyticAt ℝ X y₀)
    (hl : IsCIRLocalPivotAction 0 false (X y₀) κ k) :
    ∃ Z : D → Op, AnalyticAt ℝ Z y₀ ∧ ∀ᶠ y in 𝓝 y₀, IsPivotActionTerminal ht S (X y) (Z y) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μ))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ
  exact exists_analytic_pivotActionTerminal ht S (cirClosedEnergyGraph_state_injective hν hr 0 false)
    (denseRange_cirClosedEnergyGraph_state hν hr 0 false) X ha hκ hk
    (IsCIRLocalPivotAction.garding 0 false hl)

private theorem analytic_terminal_of_band {t : ℝ} (ht : 0 ≤ t)
    {a Q C N κ β ε : ℝ} {q c r : I₀ → ℝ → ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (h : HasCIRFrozenBand hν hr ξ 0 a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ 0 a Q C κ ε)
    (θ : ℝ → I₀) (hθ : Measurable θ)
    {w e p : E → ℝ × (ℝ × ℝ) → ℝ} {A : ℝ}
    (hf : IsCIRFrozenJetData μ w e p A)
    {y₀ : D} (g : D → E) (hg : AnalyticAt ℝ g y₀) (he : A*‖g y₀‖ ≤ ε) :
    ∃ (X : D → B[t]) (Z : D → Op),
      (∀ y, RepresentsCIRBandMarketAction hν hr ξ 0 a q c r θ
        (w (g y)) (e (g y)) (p (g y)) (X y)) ∧
      AnalyticAt ℝ Z y₀ ∧ ∀ᶠ y in 𝓝 y₀, IsPivotActionTerminal ht S (X y) (Z y) := by
  refine (h t θ hθ).elim fun b h₁ => h₁.elim fun L h₂ => h₂.elim fun R href => ?_
  refine (exists_cirFrozenJetAction hν hr ξ 0 false href.1 hf).elim fun F hF => ?_
  have hl := RepresentsCIRFrozenAction.local_of_small hν hr ξ 0 false
    href.1 hf (hF.1 (g y₀)) he hs
  have ht' := analytic_terminal_of_local hν hr ht (half_pos hκ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ) (F ∘ g) ((hF.2.2 (g y₀)).comp hg) hl
  refine ht'.elim fun Z hZ => ⟨F ∘ g,Z,?_,hZ⟩
  intro y
  refine (hF.1 (g y)).elim fun u hu => ⟨u,L,R,hu.1,fun s => ?_⟩
  filter_upwards [href.2 s,hu.2 s] with z h₀ h₁
  refine ⟨?_,?_,?_,h₀.2.2.2⟩
  · rw [h₁.1,h₀.1]
  · rw [h₁.2.1,h₀.2.1,h₀.1]
  · rw [h₁.2.2,h₀.2.2.1]

/-- On a common market neighborhood the two analytic terminal operators
realize the physical intervals of the reset schedule, independently of
the payoff layer. Coincident dates are allowed. -/
theorem exists_cirResetPairOperators
    {a Q C N κ β ε : ℝ} {q c r : I₀ → ℝ → ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (h : HasCIRFrozenBand hν hr ξ 0 a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ 0 a Q C κ ε)
    {ι : Θ → I₀} (hι : Measurable ι) (f : E → Θ × ℝ → ℝ)
    (hf : ∀ θ : ℝ → Θ, Measurable θ → HasCIRScalarFrozenData μ f
      (fun z v => deriv (fun x => f z (v.1,x)) v.2) K θ)
    (g : D → E × E) {y₀ : D} (hg : AnalyticAt ℝ g y₀)
    (he : ‖g y₀‖ ≤ cirIncrementJetTolerance ε)
    (d : Fin 3 → Θ) (hd : Monotone d) :
    ∃ Z : Fin 2 → D → Op, (∀ i, AnalyticAt ℝ (Z i) y₀) ∧
      ∀ᶠ y in 𝓝 y₀, ∀ i : Fin 2,
        IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
          (fun t x => f (g y).1 (cl t,x)) (fun t => deriv (fun x => f (g y).1 (cl t,x)))
          (fun t x => f (g y).2 (cl t,x)) (d i.castSucc).val (d i.succ).val (Z i y) := by
  have hk : K*‖g y₀‖ ≤ ε := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K)).trans_eq
    (mul_div_cancel₀ ε (by positivity : K ≠ 0))
  let θ := fun (i : Fin 2) (u : ℝ) => cl ((d i.castSucc).val + u)
  have hθ (i) : Measurable (θ i) :=
    (clampTimeInterval hT).measurable.comp (measurable_const.add measurable_id)
  have hst (i : Fin 2) : (d i.castSucc).val ≤ (d i.succ).val := hd (Fin.castSucc_le_succ i)
  choose X Z hX hZ ht using fun i => analytic_terminal_of_band hν hr ξ
    (sub_nonneg.mpr (hst i)) hκ hβ h hs (ι ∘ θ i) (hι.comp (hθ i)) (hf _ (hθ i)) g hg hk
  refine ⟨Z,hZ,(eventually_all.mpr ht).mono fun y hy i => ?_⟩
  exact isCIRBandStep_of_shift hν hr ξ 0 (w := fun y => f (g y).1) (p := fun y => f (g y).2)
    (ι := ι) (y₀ := y) (d := fun y v => deriv (fun x => f (g y).1 (v.1,x)) v.2)
    (clampTimeInterval hT) (hst i) (hX i y) (hy i)

end DufetelleMath.MathematicalFinance
