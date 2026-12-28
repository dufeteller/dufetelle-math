/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the local CIR form against fixed energy vectors. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)

local notation "Z" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- The coefficient admits a jointly measurable representative that agrees
with its designated spatial class at every time. -/
def HasCIRMeasurableField (a : ℝ → B) : Prop :=
  ∃ f : ℝ × Z → ℝ, Measurable f ∧ ∀ t, ∀ᵐ z ∂μ, a t z = f (t,z)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

private theorem measurable_graph_component_snd (u : V) (i : Fin 3) :
    Measurable (fun p : ℝ × Z => S[i] u p.2) :=
  (Lp.stronglyMeasurable (S[i] u)).measurable.comp measurable_snd

private theorem exists_measurable_cirLocalHorizontalFlux (a b c : ℝ → B)
    (ha : HasCIRMeasurableField j heavy a) (hb : HasCIRMeasurableField j heavy b)
    (hc : HasCIRMeasurableField j heavy c) (u : V) :
    ∃ F : ℝ × Z → ℝ, Measurable F ∧ ∀ t, ∀ᵐ z ∂μ,
      cirLocalHorizontalFlux hν hr j heavy (a t) (b t) (c t) u z = F (t,z) := by
  obtain ⟨A, hA, ea⟩ := ha
  obtain ⟨D, hD, eb⟩ := hb
  obtain ⟨C, hC, ec⟩ := hc
  let m (p : ℝ × Z) := rate * p.2.2 / ν
  let F (p : ℝ × Z) := A p / 2 * S[1] u p.2 + C p / Real.sqrt (rate/ν) * S[2] u p.2 +
    (D p * m p + C p * (ν - rate*p.2.2)) * S[0] u p.2 / Real.sqrt (m p)
  refine ⟨F, ?_, ?_⟩
  · have hm : Measurable m := by unfold m; fun_prop
    have hS := measurable_graph_component_snd j heavy u
    unfold F
    exact (((hA.div_const _).mul (hS 1)).add ((hC.div_const _).mul (hS 2))).add
      ((((hD.mul hm).add (hC.mul (by fun_prop))).mul (hS 0)).div hm.sqrt)
  · intro t
    filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy (a t) (b t) (c t) u,
      ea t, eb t, ec t] with z hz ha' hb' hc'
    rw [hz, ha', hb', hc']

/-- Jointly measurable representatives of the six coefficients give
measurable scalar pairings of the local form in either energy band. -/
theorem measurable_cirLocalSpatialForm_apply (a b c L σ q : ℝ → B)
    (ha : HasCIRMeasurableField j heavy a) (hb : HasCIRMeasurableField j heavy b)
    (hc : HasCIRMeasurableField j heavy c) (hL : HasCIRMeasurableField j heavy L)
    (hσ : HasCIRMeasurableField j heavy σ) (hq : HasCIRMeasurableField j heavy q)
    (u v : V) :
    Measurable (fun t => cirLocalSpatialForm hν hr ξ j heavy
      (a t) (b t) (c t) (L t) (σ t) (q t) u v) := by
  obtain ⟨F, hF, eF⟩ := exists_measurable_cirLocalHorizontalFlux hν hr j heavy a b c ha hb hc u
  obtain ⟨P, hP, eP⟩ := hL
  obtain ⟨R, hR, eR⟩ := hσ
  obtain ⟨Q, hQ, eQ⟩ := hq
  let G (p : ℝ × Z) :=
    F p * (S[1] v p.2 + P p * Real.sqrt (rate*p.2.2/ν) * S[0] v p.2) +
    (ξ^2/2 * S[2] u p.2) * (S[2] v p.2 + R p * Real.sqrt p.2.2 * S[0] v p.2)
  let H (p : ℝ × Z) := Q p * S[0] u p.2 * S[0] v p.2
  have hu := measurable_graph_component_snd j heavy u
  have hv := measurable_graph_component_snd j heavy v
  have hG : Measurable G := by
    unfold G
    exact (hF.mul ((hv 1).add ((hP.mul (by fun_prop)).mul (hv 0)))).add
      ((measurable_const.mul (hu 2)).mul ((hv 2).add ((hR.mul (by fun_prop)).mul (hv 0))))
  have hH : Measurable H := (hQ.mul (hu 0)).mul (hv 0)
  have eq : (fun t => cirLocalSpatialForm hν hr ξ j heavy
      (a t) (b t) (c t) (L t) (σ t) (q t) u v) =
      (fun t => (∫ z, G (t,z) ∂μ) + ∫ z, H (t,z) ∂μ) := by
    funext t
    rw [cirLocalSpatialForm_integral]
    congr 1
    · apply integral_congr_ae
      filter_upwards [eF t, eP t, eR t] with z hf hp hr'
      rw [hf, hp, hr']
    · apply integral_congr_ae
      filter_upwards [eQ t] with z hq'
      rw [hq']
  rw [eq]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable.add
    hH.stronglyMeasurable.integral_prod_right'.measurable

end DufetelleMath.MathematicalFinance
