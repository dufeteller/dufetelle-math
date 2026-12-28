/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTestDerivative
import DufetelleMath.MathematicalFinance.CIRMovingPenaltyTest
import DufetelleMath.MathematicalFinance.CIRMovingLightCombined

/-! Regularity of the inverse tilt on the common time window. -/
open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "c₀" => cirMovingLightPenalty hν hr a₀ a₁ r B ξ
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "α[" t "]" => R-L*(t:ℝ)
local notation "C" => (L/2) • P

noncomputable def cirMovingTestPath (t : Θ) : V →L[ℝ] V :=
  cirEnergyGraph_inverseTilt hν hr (j : ℝ) false α[t]
    (cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')).1.le

local notation "D" => cirMovingTestPath hν hr j s hT'

include hT in
theorem cirMovingTestPath_lipschitz :
    ∃ K : ℝ, ∀ t u : Θ, ‖D t-D u‖ ≤ K*‖(t:ℝ)-(u:ℝ)‖ := by
  let s₀ := s ⟨0,le_rfl,hT⟩
  have hp := (cirMovingPrincipalRadius_range hν hr s₀.positive
    ((s₀.bounds 0).1.trans (s₀.bounds 0).2) s₀.gap).1
  have hi (t : Θ) : α[t] ∈ Icc (R/2) R := by
    have h := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
    exact ⟨h.2.1,h.2.2.1⟩
  let K := (1/(R/2)+(1/2+R/(2*(R/2)))*Real.sqrt (2*(ν+1)/rate+4/rate^2))
  refine ⟨K*|L|,fun t u => ?_⟩
  have h : ‖D t-D u‖ ≤ K*|α[t]-α[u]| :=
    norm_cirEnergyGraph_inverseTilt_sub_le hν hr (j:ℝ) false (half_pos hp) (hi t) (hi u)
  rw [show α[t]-α[u] = -(L*((t:ℝ)-(u:ℝ))) by ring,abs_neg,abs_mul,← mul_assoc] at h
  exact h

include hT in
theorem continuous_cirMovingTestPath : Continuous D := by
  obtain ⟨K,hK⟩ := cirMovingTestPath_lipschitz hν hr j s hT hT'
  exact continuous_of_tilt_bound (continuous_subtype_val (p := fun t => t ∈ Θ))
    fun t u => (hK t u).trans_eq (mul_comm _ _)

local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

theorem hasDerivAt_cirMovingTestPath (u v : V) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => inner ℝ (S u) (S (D (π₀ r) v))) (C u (D (π₀ t) v)) t := by
  have he (r : ℝ) (hr' : r ∈ Θ) : 0 < α[r] :=
    (cirMovingCommonTilt_range hν hr (s ⟨r,hr'⟩) hr'.1 (hr'.2.trans hT')).1
  refine hasDerivAt_cirMovingPivotTest hν hr (j:ℝ) false ht u v
    (fun r => D (π₀ r) v) (he t (Ioo_subset_Icc_self ht)) ?_
  intro r hr'
  refine ⟨(he r hr').le,?_⟩
  rw [projIcc_of_mem hT hr']
  rfl

include s hT' in
theorem continuous_cirMovingMarginalDamping :
    Continuous (fun t : Θ => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ t) := by
  have hn (t : Θ) : 0 < rate+α[t] := add_pos hr
    (cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')).1
  have ha : Continuous (fun t : Θ => rate+α[t]) :=
    continuous_const.add (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hb : Continuous (fun t : Θ => rate/(rate+α[t])) :=
    continuous_const.div ha (fun t => (hn t).ne')
  exact continuous_const.mul (hb.rpow_const (fun t => Or.inl (div_pos hr (hn t)).ne'))

end DufetelleMath.MathematicalFinance
