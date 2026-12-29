/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMixedExchange

/-! Pointwise mixed currents against the corrected price and factor tests. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open DufetelleMath.MeasureTheory
open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
variable (α : ℝ) (ha : 0 ≤ α)
local notation "D" => cirPivotInverseTilt hν (rate := rate) j false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr j false α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr j false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr j false (-α)

local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "M" => lpTopMultiplier μe 2
local notation "F" => cirCovarianceFlux hν hr j false
local notation "K" => cirMixedVerticalFlux hν hr j
local notation "δ" => Real.sqrt (rate/ν)
local notation "A[" l "]" => cirEnergyFluxTestCoordinate hν hr j false false
  (Lp.aestronglyMeasurable l) (ae_norm_le_Lp_top l)

private theorem exists_mixed_coefficient (μ : Measure (ℝ × ℝ)) {c : ℝ → ℝ} {M₀ : ℝ}
    (hc : Measurable c) (hb : ∀ x, |c x| ≤ M₀) :
    ∃ b : Lp ℝ ⊤ μ, ∀ᵐ z ∂μ, b z = c z.1 := by
  have h : MemLp (fun z => c z.1) ⊤ μ := memLp_top_of_bound
    (hc.comp measurable_fst).aestronglyMeasurable M₀ (ae_of_all _ fun z => hb z.1)
  exact ⟨_,h.coeFn_toLp⟩

variable {b₀ : ℝ} (d : CIRMovingDriftAt b₀)
local notation "U" => cirMovingPriceCorrection hν hr j false d

include ha in
theorem cirMovingMixedExchange_of_ae (u : V) {c q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore j x - q x)
    {C : ℝ} (hb : ∀ x, |c x| ≤ C ∧ |deriv c x + c x * q x| ≤ C)
    (f g : H)
    (hf : f =ᵐ[μe] fun z => c z.1 * (1/δ*G u z + (ν-rate*z.2)*S u z/Real.sqrt (rate*z.2/ν)))
    (hg : g =ᵐ[μe] fun z => c z.1/δ*X u z + (deriv c z.1 + c z.1*q z.1)*Real.sqrt z.2*S u z)
    (v : V) :
    ⟪g,Z v⟫_ℝ = ⟪f,X v + U v⟫_ℝ := by
  have he := exists_mixed_coefficient μe hc.continuous.measurable (fun x => (hb x).1)
  have he' := exists_mixed_coefficient μe
    (hc.continuous_deriv_one.add (hc.continuous.mul hq)).measurable (fun x => (hb x).2)
  have he'' := exists_mixed_coefficient μe d.measurable_score d.bound_score
  let c₀ := he.choose
  let d₀ := he'.choose
  let l := he''.choose
  have ec : ∀ᵐ z ∂μe, c₀ z = c z.1 := he.choose_spec
  have ed : ∀ᵐ z ∂μe, d₀ z = deriv c z.1 + c z.1 * q z.1 := he'.choose_spec
  have el : ∀ᵐ z ∂μe, l z = d.score z.1 := he''.choose_spec
  have hg' : g = K c₀ d₀ u := by
    apply Lp.ext
    filter_upwards [hg,cirMixedVerticalFlux_ae hν hr j c₀ d₀ u,ec,ed] with z h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
  have hl' : X v + U v = A[l] v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (X v) (U v),cirMovingPriceCorrection_ae hν hr j false d v,
      cirEnergyFluxTestCoordinate_ae hν hr j false false (Lp.aestronglyMeasurable l)
        (ae_norm_le_Lp_top l) v,el] with z h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,h₃,h₄]
    simp only [Bool.false_eq_true,↓reduceIte]
  rw [hg',hl']
  refine cirMovingMixedExchange hν hr j α ha u c₀ d₀ l hc hq ec ed
    (el.mono fun z ez => ez.trans (hl z.1)) f ?_ v
  filter_upwards [hf,ec] with z ht ez
  rw [ht,ez]

end DufetelleMath.MathematicalFinance
