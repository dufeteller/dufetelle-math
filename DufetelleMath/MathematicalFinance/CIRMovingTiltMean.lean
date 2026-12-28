/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCurrent

/-! Vanishing of the normalized gamma moment for the moving current
after return to the physical weight. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) false α ha
local notation "F" => cirMovingHorizontalCurrent hν hr j false s ξ d α ha hb
private theorem priceRepresentative (m : Measure (ℝ × ℝ)) {C : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (h : ∀ x, |f x| ≤ C) :
    ∃ a : Lp ℝ ⊤ m, a =ᵐ[m] fun z => f z.1 := by
  have hp : MemLp (fun z : ℝ × ℝ => f z.1) ⊤ m := memLp_top_of_bound
    (hf.comp measurable_fst).aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact h _)
  exact ⟨hp.toLp _,hp.coeFn_toLp⟩

theorem cirMovingHorizontalCurrent_light_gammaMoment_zero
    (hc : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u : V) : cirLightFluxGammaMoment hν hr (j : ℝ) (D (F u)) = 0 := by
  have hs : ∀ x, |s.a x| ≤ a₁ := fun x => by
    rw [abs_of_pos (s.positive.trans_le (s.bounds x).1)]
    exact (s.bounds x).2
  obtain ⟨a,ea⟩ := priceRepresentative μ s.measurable_a hs
  obtain ⟨b,eb⟩ := priceRepresentative μ d.smooth_D.continuous.measurable d.abs_D
  obtain ⟨c,ec⟩ := priceRepresentative μ d.smooth_c.continuous.measurable d.abs_c
  rw [cirMovingHorizontalCurrent_inverseTilt hν hr j s ξ d α ha hb hc a b c ea eb ec u]
  exact cirLinearizedHorizontalFlux_light_gammaMoment_zero hν hr (j : ℝ) a b c
    s.a d.D d.c ea eb ec (T u)

end DufetelleMath.MathematicalFinance
