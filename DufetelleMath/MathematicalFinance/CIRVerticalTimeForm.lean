/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandAction
import DufetelleMath.MathematicalFinance.CIRAnalyticVerticalAction

/-! The vertical correction is determined by the factor direction at each date. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "W" => (B × B × B)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "P" => (cirFactorDirections T₀ : Type)

/-- Physical vertical correction at the selected date, read in the light band. -/
def IsCIRVerticalTimeForm (z : P) (i : Θ) (A : Y) : Prop :=
  ∃ v : W, A = cirPerturbedVerticalEnergyForm hν hr j false v 0 ∧ ∀ᵐ r ∂μ,
    v.1 r = 2*cirFactorDirectionE (cirFactorSquare ξ z) i r.2 ∧
    v.2.1 r = cirFactorDirectionD (cirFactorSquare ξ z) i r.2 ∧
    v.2.2 r = cirFactorDirectionB (cirFactorSquare ξ z) i r.2

/-- All representatives of the three coefficients give the same spatial form. -/
theorem IsCIRVerticalTimeForm.unique {z : P} {i : Θ} {A A' : Y}
    (h : IsCIRVerticalTimeForm hν hr ξ j z i A)
    (h' : IsCIRVerticalTimeForm hν hr ξ j z i A') : A = A' := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨w,rfl,hw⟩ := h'
  have he : v = w := by
    refine Prod.ext (Lp.ext ?_) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
    · exact (hv.and hw).mono fun _ e => e.1.1.trans e.2.1.symm
    · exact (hv.and hw).mono fun _ e => e.1.2.1.trans e.2.2.1.symm
    · exact (hv.and hw).mono fun _ e => e.1.2.2.trans e.2.2.2.symm
  rw [he]

/-- Every measurable schedule gives an analytic correction with the same
bound, computed from the transformed direction at the base market. -/
theorem hasCIRBandCorrection_vertical {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : D → P) {p : D} (hg : AnalyticAt ℝ g p) :
    HasCIRBandCorrection (ν := ν) (rate := rate) j
      (fun y i => IsCIRVerticalTimeForm hν hr ξ j (g y) i) p
      (cirPerturbedVerticalFluxConstant ν rate*2*‖cirFactorSquare ξ (g p)‖) := by
  intro T θ hθ
  obtain ⟨z,he,hz⟩ := exists_cirAnalyticVerticalAction (T := T) hν hr j θ hθ ξ g hg
  exact ⟨_,hz,fun t y => ⟨z t y,rfl,he t y⟩⟩

end DufetelleMath.MathematicalFinance
