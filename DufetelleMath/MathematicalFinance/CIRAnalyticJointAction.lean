/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticCurrentFields

/-! Joint price and covariance operators for four analytic coefficient maps. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {ν rate T₀ : ℝ} (j : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "V" => boundedFieldValue

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => cirJointCurrentForm hν hr j

local notation "Quad" => (F × F × F × F)

/-- The four coefficient maps and a schedule determine the extra action.
Its Gårding cost is the maximum of the four physical coefficient norms
at the market times the common spatial constant. -/
theorem exists_cirAnalyticJointAction
    (θ : ℝ → Θ) (hθ : Measurable θ) (L : ℝ → B) (hL : Field L)
    {K : ℝ} (hK : 0 ≤ K) (hl : ∀ᵐ t ∂τ, ‖L t‖ ≤ K)
    (a b c d : D → F) {p : D} (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hc : AnalyticAt ℝ c p) (hd : AnalyticAt ℝ d p) :
    ∃ A B₀ C G : ℝ → D → B,
      (∀ t y, ∀ᵐ z ∂μ, A t y z = V (a y) (θ t,z) ∧ B₀ t y z = V (b y) (θ t,z) ∧
        C t y z = V (c y) (θ t,z) ∧ G t y z = V (d y) (θ t,z)) ∧
      HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j
        (fun t y => J (A t y) (B₀ t y) (C t y) (G t y) (L t)) p
        (cirJointCurrentBudget ν rate K*‖(a p,b p,c p,d p)‖) := by
  let g : D → Quad := fun y => (a y,b y,c y,d y)
  have hg : AnalyticAt ℝ g p := ha.prod (hb.prod (hc.prod hd))
  let A := ContinuousLinearMap.fst ℝ F (F × F × F)
  let R := ContinuousLinearMap.snd ℝ F (F × F × F)
  let B₀ := (ContinuousLinearMap.fst ℝ F (F × F)).comp R
  let S := (ContinuousLinearMap.snd ℝ F (F × F)).comp R
  let C := (ContinuousLinearMap.fst ℝ F F).comp S
  let G := (ContinuousLinearMap.snd ℝ F F).comp S
  have h := exists_cirAnalyticCurrentFields j hν hr θ hθ L hL hK hl A B₀ C G
    (fun x => norm_fst_le x) (fun x => (norm_fst_le x.2).trans (norm_snd_le x))
    (fun x => (norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))
    (fun x => (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))) g hg
  rw [mul_one] at h
  exact h

end DufetelleMath.MathematicalFinance
