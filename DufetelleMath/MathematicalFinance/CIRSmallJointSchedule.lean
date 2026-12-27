/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmallAnalyticFields
import DufetelleMath.MathematicalFinance.CIRAnalyticJointAction

/-! One smallness neighborhood for the joint corrections on all intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {ν rate T₀ : ℝ} (j : ℝ)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "V" => boundedFieldValue

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "J" => cirJointCurrentForm hν hr j

local notation "Quad" => (F × F × F × F)

local notation "P" => (D → Ω → ℝ)
local notation "Cost" => cirJointCurrentBudget ν rate

/-- Uniform realization at the market. The cost is fixed before choosing
the interval, its clock and its bounded price score. -/
def HasCIRJointActionAt (p : D) (K δ : ℝ) (a b c d : P) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → Θ), Measurable θ → ∀ L : ℝ → B, Field L →
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖L t‖ ≤ K) →
    ∃ A B₀ C G : ℝ → D → B,
      (∀ t y, ∀ᵐ z ∂μ, A t y z = a y (θ t,z) ∧ B₀ t y z = b y (θ t,z) ∧
        C t y z = c y (θ t,z) ∧ G t y z = d y (θ t,z)) ∧
      HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j
        (fun t y => J (A t y) (B₀ t y) (C t y) (G t y) (L t)) p δ

theorem eventually_cirSmallJointAction {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    {p : D} {a b c d : P}
    (ha : IsAnalyticBoundedField p a) (hb : IsAnalyticBoundedField p b)
    (hc : IsAnalyticBoundedField p c) (hd : IsAnalyticBoundedField p d)
    (hz : ∀ z, a p z = 0 ∧ b p z = 0 ∧ c p z = 0 ∧ d p z = 0) :
    ∀ᶠ y in 𝓝 p, ∃ δ, δ ≤ Cost K*ε ∧ HasCIRJointActionAt j hν hr y K δ a b c d := by
  have ea := ha.eventually_small (fun z => (hz z).1) hε
  have eb := hb.eventually_small (fun z => (hz z).2.1) hε
  have ec := hc.eventually_small (fun z => (hz z).2.2.1) hε
  have ed := hd.eventually_small (fun z => (hz z).2.2.2) hε
  refine (ea.and (eb.and (ec.and ed))).mono fun y hy => ?_
  obtain ⟨⟨a',ha',h₁,n₁⟩,⟨b',hb',h₂,n₂⟩,⟨c',hc',h₃,n₃⟩,⟨d',hd',h₄,n₄⟩⟩ := hy
  have hn : ‖(a' y,b' y,c' y,d' y)‖ ≤ ε := max_le n₁ (max_le n₂ (max_le n₃ n₄))
  refine ⟨_,mul_le_mul_of_nonneg_left hn (cirJointCurrentBudget_nonneg ν rate hK),?_⟩
  intro T θ hθ L hL hl
  have h := exists_cirAnalyticJointAction j hν hr θ hθ L hL hK hl a' b' c' d' ha' hb' hc' hd'
  refine h.elim fun A r => r.elim fun B₀ r => r.elim fun C r => r.elim fun G r =>
    ⟨A,B₀,C,G,?_,r.2⟩
  intro t x
  exact (r.1 t x).mono fun z h =>
    ⟨h.1.trans (h₁ _ _),h.2.1.trans (h₂ _ _),h.2.2.1.trans (h₃ _ _),h.2.2.2.trans (h₄ _ _)⟩

end DufetelleMath.MathematicalFinance
