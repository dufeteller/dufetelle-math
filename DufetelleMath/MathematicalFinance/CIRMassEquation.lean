/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassSpatialTest
import DufetelleMath.MathematicalFinance.CIRMassTestCurve
import DufetelleMath.MathematicalFinance.CIRMassProfilePairing
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation
import Foundations.Analysis.PivotConservation

/-! Mass conservation from the order-zero equation on the central light band. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "F" => cirPhysicalJetSource ν rate 0 T false
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

/-- The multipliers of a moving mass test are the logarithmic correction
in price and the relative time derivative of the reference. -/
def IsCIRMassEquationAt (ξ : ℝ) (f d : ℝ → ℝ) (u : V)
    (du : V →L[ℝ] ℝ) (F₀ : H × H) : Prop :=
  ∃ a b c L r : B,
    (∀ᵐ z ∂μ, deriv f z.1 = - L z * f z.1) ∧
    (∀ᵐ z ∂μ, d z.1 = r z * f z.1) ∧
    du + cirFullLinearizedSpatialForm hν hr 0 ξ a b c L r u =
      cirPhysicalFluxPairSource hν hr 0 false L 0 F₀

private theorem moving_mass_test {ξ : ℝ} (f d : ℝ → ℝ) (u w : V)
    (du : V →L[ℝ] ℝ) (F₀ : H × H)
    (h : IsCIRMassEquationAt hν hr ξ f d u du F₀)
    (hw : ∀ᵐ z ∂μ, S[0] w z = f z.1)
    (hx : ∀ᵐ z ∂μ, S[1] w z = deriv f z.1 * Real.sqrt (rate*z.2/ν)) (hy : S[2] w = 0) :
    ∃ v : H, (∀ᵐ z ∂μ, v z = d z.1) ∧ ⟪S[0] u, v⟫_ℝ = - du w := by
  obtain ⟨a,b,c,L,r,hL,hr',he⟩ := h
  let v := boundedRealLpMultiplier (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) (S[0] w)
  have hv : ∀ᵐ z ∂μ, v z = r z * S[0] w z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable r) (ae_norm_le_Lp_top r) (S[0] w)
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,hw,hr'] with z h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · have h₀ : ∀ᵐ z ∂μ, S[1] w z = - L z * Real.sqrt (rate*z.2/ν) * S[0] w z := by
      filter_upwards [hx,hw,hL] with z h₁ h₂ h₃
      rw [h₁,h₂,h₃,mul_right_comm]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans
      (cirFullLinearizedSpatialForm_mass_test hν hr 0 ξ a b c L r u w du F₀ v h₀ hy he hv))

/-- For an arbitrary input pair the physical perturbation has zero mass
at every date. The reaction cancels the moving weight derivative. -/
theorem cirMassEquation_conserved (ξ : ℝ) (f d : ℝ → ℝ → ℝ) {M N : ℝ}
    (hs : ∀ t ∈ Θ, ContDiff ℝ ∞ (f t))
    (hB : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ M ∧ ‖deriv (f t) x‖ ≤ M)
    (hf : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hx : ∀ x, ContinuousOn (fun t => deriv (f t) x) Θ)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x) (d t x) t)
    (hN : ∀ t ∈ Ioo 0 T, ∀ x, ‖d t x‖ ≤ N)
    (g : G) (y : F)
    (he : ∀ᵐ t ∂τ, IsCIRMassEquationAt hν hr ξ (f t) (d t) (g.val.1 t) (g.val.2 t) (y t))
    (t : Θ) :
    ∃ v : H, (∀ᵐ z ∂μ, v z = f t.val z.1) ∧ ⟪Tr[g] t, v⟫_ℝ = 0 := by
  have hh₀ := exists_cirMassTestCurve hν hr hT.le f hs hB hf hx
  let w := hh₀.choose
  have hw := hh₀.choose_spec.1
  have hw' := hh₀.choose_spec.2
  let v := fun s => S[0] (w s)
  have hv : ∀ s ∈ Θ, ∀ᵐ z ∂μ, v s z = f s z.1 := fun s h => (hw' s h).1
  have hK := (exists_cirMassProfile_lipschitz hν hr f d v hv hf hd hN).choose_spec.2
  refine ⟨v t.val,hv _ t.prop,zeroTracePivotTrace_conserved hT S[0] g w hw hK ?_ t⟩
  have hmem : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine (hmem.and he).mono fun s h₀ => ?_
  have h := h₀.1
  have hs' := h₀.2
  have hh := hw' s (Ioo_subset_Icc_self h)
  have hm := moving_mass_test hν hr (f s) (d s) (g.val.1 s) (w s)
    (g.val.2 s) (y s) hs' hh.1 hh.2.1 hh.2.2
  exact (hasDerivAt_cirMassProfile_inner hν hr f d v hv hd hN s h hm.choose hm.choose_spec.1
    (S[0] (g.val.1 s))).congr_deriv hm.choose_spec.2

end DufetelleMath.MathematicalFinance
