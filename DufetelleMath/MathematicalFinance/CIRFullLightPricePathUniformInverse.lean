/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionPricePathBudgets
import DufetelleMath.MathematicalFinance.CIRCenteredPricePathUniformInverse
import DufetelleMath.MathematicalFinance.CIRCollectedScalarUniformInverse
import DufetelleMath.MathematicalFinance.CIRLightPricePathFormNorm

/-! Simultaneous center- and duration-uniform inverse of the complete light CIR equation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullLightPathUniformGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullLightPathUniformGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (Lp (V →L[ℝ] ℝ) 2 τ : Type)
local notation "P" => cirLightPriceCoefficientPath hν hr j
local notation "C" => cirHardyMultiplierBudget ν rate false

local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)

noncomputable local instance cirPhysicalUniformLightScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirPhysicalUniformLightScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirPhysicalUniformLightCenteredGroup : NormedAddCommGroup V₁ :=
  (K₁).normedAddCommGroup

noncomputable local instance cirPhysicalUniformLightCenteredSpace : NormedSpace ℝ V₁ :=
  (K₁).normedSpace

private theorem inverse_equiv_bound_of_pointwise {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) {K : ℝ} (hK : 0 ≤ K)
    (h : A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K*‖A u‖) :
    ∃ E : X ≃L[ℝ] Z, E.toContinuousLinearMap = A ∧ ‖E.symm.toContinuousLinearMap‖ ≤ K := by
  obtain ⟨⟨E,hE⟩,hbound⟩ := h
  refine ⟨E,hE,ContinuousLinearMap.opNorm_le_bound _ hK fun y => ?_⟩
  have he : A (E.symm y) = y := (DFunLike.congr_fun hE.symm (E.symm y)).trans (E.apply_symm_apply y)
  exact (hbound (E.symm y)).trans_eq (congrArg (fun z : Z => K*‖z‖) he)

/-- The diagonal Gårding budgets and the spatial current envelopes give
one bound for the complete physical light evolution inverse on all initial
subintervals and price centers sharing those data. -/
theorem exists_cirFullLightPricePathInverse_uniform_bound (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L q : C(Θ,B₀)) {aMin κ β M Kloc Kctr : ℝ} (haMin : 0 < aMin) (hκ : 0 < κ)
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (hK₀ : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j false false‖ ≤ Kloc)
    (hK₁ : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j false true‖ ≤ Kctr)
    (ha : ∀ t, ∀ᵐ x ∂w, aMin ≤ a t x) (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M)
    (hL : ∀ t, ‖L t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P a t) (P D t) (P c t) (P L t) 0 (P q t) u u+
        β*‖S u‖^2) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let m := aMin/2
    let A₀ := M/2
    let lower := M+M*A₀
    let Q₀ := M+M*M
    let k := m+lower^2/m+2*Q₀
    let Bs := max (Real.exp (k*T₀)/(m/2)) (1+(A₀+lower+Q₀)*Real.exp (k*T₀)/(m/2))
    let Dloc := Kloc*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
    let Dctr := Kctr*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
    let Bc := max (Real.exp ((2*β)*T₀)/κ) (1+Dctr*Real.exp ((2*β)*T₀)/κ)
    let d := Real.sqrt (1+ν/(ν-1))
    let C₀ := 2+2*d
    let C₁ := 1+((1+d)*Dctr+d*Dloc)
    ∃ E : G ≃L[ℝ] Y,
      E.toContinuousLinearMap = cirFullLightEvolution hν hr ξ j (lift a) (lift D) (lift c) (lift L) (lift q) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ C₀*max Bs (Bc*(1+C₁*C₀*Bs)) := by
  intro lift m A₀ lower Q₀ k Bs Dloc Dctr Bc d C₀ C₁
  have haB (t : Θ) : ‖a t‖ ≤ M := (norm_fst_le (a t,D t,c t)).trans (hb t)
  have hDB (t : Θ) : ‖D t‖ ≤ M := (norm_fst_le (D t,c t)).trans ((norm_snd_le (a t,D t,c t)).trans (hb t))
  have hb' (t : Θ) : ‖(P a t,P D t,P c t)‖ ≤ M := by
    have h₀ := norm_cirLightPriceCoefficientPath_apply hν hr j a t
    have h₁ := norm_cirLightPriceCoefficientPath_apply hν hr j D t
    have h₂ := norm_cirLightPriceCoefficientPath_apply hν hr j c t
    exact (max_le_max h₀.le (max_le_max h₁.le h₂.le)).trans (hb t)
  have hL' (t : Θ) : ‖P L t‖ ≤ M := (norm_cirLightPriceCoefficientPath_apply hν hr j L t).trans_le (hL t)
  have hq' (t : Θ) : ‖P q t‖ ≤ M := (norm_cirLightPriceCoefficientPath_apply hν hr j q t).trans_le (hq t)
  have hs := exists_cirCollectedScalarEvolutionEquiv_uniform_bound hν hr j hT hT₀
    a D L q haMin hM hM hM hM ha haB hDB hL hq
  let Es := hs.choose
  have hEs := hs.choose_spec.1
  have hBs : ‖Es.symm.toContinuousLinearMap‖ ≤ Bs := hs.choose_spec.2
  let B₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift D) (lift c) (lift L) 0 (lift q) 0
  have hCinv := cirCenteredPricePathInverse_uniform_bound hν hr ξ j hT hT₀ a D c L q hκ hβ hM hK₁ hb' hL' hq' hG
  have hBc₀ : 0 ≤ Bc := le_trans (by positivity : 0 ≤ Real.exp ((2*β)*T₀)/κ) (le_max_left _ _)
  have ht := inverse_equiv_bound_of_pointwise (zeroTraceEvolutionOfClass Jc B₁) hBc₀ hCinv
  let Ec := ht.choose
  have hEc := ht.choose_spec.1
  have hBc : ‖Ec.symm.toContinuousLinearMap‖ ≤ Bc := ht.choose_spec.2
  have hFl := norm_cirLightBochnerForm_of_pricePaths hν hr ξ j hT false a D c L q hM hK₀ hb hL hq
  have hFc := norm_cirLightBochnerForm_of_pricePaths hν hr ξ j hT true a D c L q hM hK₁ hb hL hq
  exact exists_cirFullLightEvolutionEquiv_with_pricePathBudget hν hr ξ j hT a D c L q Es Ec
    hBs hBc hEs hEc hFl hFc

end DufetelleMath.MathematicalFinance
