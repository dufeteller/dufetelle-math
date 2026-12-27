/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeasurableLocalForm
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding

/-! Measurability of the additional vertical current paired with a light energy test. -/

open MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Z" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" d "]" => cirClosedEnergyGraph_component ν rate μ d
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false

private theorem vertical_light_integral (a b c : B) (u v : V) :
    cirPerturbedVerticalEnergyForm hν hr j false (a,b,c) 0 u v =
      ∫ z, cirPerturbedVerticalFluxHardy hν hr j false a b c u z * S[2] v z ∂μ := by
  let F := cirPerturbedVerticalFluxHardy hν hr j false a b c
  let T := cirFluxTestScoreCoefficientMap hν hr j false true
  change ⟪F u,(S[2]+T 0) v⟫_ℝ + ⟪(0 : H),0⟫_ℝ = _
  rw [map_zero,add_zero,inner_zero_right,add_zero,L2.inner_def]
  simp only [Real.inner_apply]
  rfl

/-- Jointly measurable representatives for the three bounded coefficients suffice
for scalar measurability on the light band, without norm continuity in time. -/
theorem measurable_cirPerturbedVerticalEnergyForm (a b c : ℝ → B)
    (ha : Field a) (hb : Field b) (hc : Field c) (u v : V) :
    Measurable (fun t => cirPerturbedVerticalEnergyForm hν hr j false (a t,b t,c t) 0 u v) := by
  obtain ⟨A,hA,eA⟩ := ha
  obtain ⟨D,hD,eD⟩ := hb
  obtain ⟨C,hC,eC⟩ := hc
  let G (p : ℝ × Z) := ((A p/2)*S[2] u p.2 +
    (((ν-rate*p.2.2)*A p/2+D p-(1+p.2.2)*C p)/Real.sqrt p.2.2)*S[0] u p.2) * S[2] v p.2
  have hS (w : V) (i : Fin 3) : Measurable (fun p : ℝ × Z => S[i] w p.2) :=
    (Lp.stronglyMeasurable (S[i] w)).measurable.comp measurable_snd
  have hG : Measurable G := by
    have h₁ : Measurable (fun p : ℝ × Z => ν-rate*p.2.2) := by fun_prop
    have h₂ : Measurable (fun p : ℝ × Z => 1+p.2.2) := by fun_prop
    have h₃ : Measurable (fun p : ℝ × Z => Real.sqrt p.2.2) := by fun_prop
    have hm := ((((h₁.mul hA).div_const 2).add hD).sub (h₂.mul hC)).div h₃
    exact (((hA.div_const 2).mul (hS u 2)).add (hm.mul (hS u 0))).mul (hS v 2)
  have he : (fun t => cirPerturbedVerticalEnergyForm hν hr j false (a t,b t,c t) 0 u v) =
      fun t => ∫ z, G (t,z) ∂μ := by
    funext t
    rw [vertical_light_integral]
    apply integral_congr_ae
    filter_upwards [cirPerturbedVerticalFluxHardy_ae hν hr j false (a t) (b t) (c t) u,
      eA t,eD t,eC t] with z hF ha' hb' hc'
    rw [hF,ha',hb',hc']
  rw [he]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

end DufetelleMath.MathematicalFinance
