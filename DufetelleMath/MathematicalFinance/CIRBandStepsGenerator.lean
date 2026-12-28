/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStepTrace
import DufetelleMath.MathematicalFinance.CIRBandStepMass

/-! Signed generator balance on an arbitrary pricing interval. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Path" => (ℝ → ℝ → ℝ)

variable {a : ℝ} {q c r w d p f g Q : ℝ → ℝ → ℝ}
local notation "Op" => (H →L[ℝ] H)
local notation "Step" => IsCIRBandStep hν hr ξ 0 a q c r w d p
local notation "price[" i "]" => fun x => a*(1+w i x)
local notation "cross[" i "]" => fun x => c i x*(1+p i x)

local notation "Gen[" i "]" => cirPhysicalSpatialGenerator ν rate ξ (price[i]) (cross[i])

/-- The signed law on the interval solves the physical generator
identity, with no restriction on the trace of the test at zero. -/
theorem cirBandSteps_generator {Z : ℝ → Op}
    (h : ∀ b, s ≤ b → b ≤ t → Step s b (Z b))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hh : IsCIRBandProfile T q c r w d p f g)
    (hp : IsCIRBandReference ν rate T Q f) (v : H)
    (φ : ℝ × ℝ → ℝ) (hφ : IsCIRGeneratorTest φ) :
    let b := fun u => ∫ z, Z (s+u) v z * Gen[(s+u)] φ z ∂cirPriceGammaLaw ν rate (Q (s+u))
    IntegrableOn b (Ioc 0 (t-s)) ∧
      (∫ z, Z t v z * φ z ∂cirPriceGammaLaw ν rate (Q t)) -
      (∫ z, v z * φ z ∂cirPriceGammaLaw ν rate (Q s)) = ∫ u in Ioc 0 (t-s), b u := by
  intro b
  refine (h t hst le_rfl).elim fun _ hl => hl.elim fun L hA => hA.elim fun A ha =>
    ha.1.elim fun R hX => hX.elim fun X hx => ?_
  have hD : 0 ≤ t-s := sub_nonneg.mpr hst
  have he := IsCIRBandProfile.equation hν hr ξ hh hs ht ha.2.1 ha.2.2 (X v)
  have hc := cirPivotAction_generatorBalance hν hr hD ξ (fun u => price[(s+u)])
    (fun u => cross[(s+u)]) (fun u => f (s+u)) (fun u => g (s+u))
    (hh.1.shift hs ht) hx.1 v he φ hφ
  let k := fun u => cirGeneratorIntegral ξ (price[(s+u)]) (cross[(s+u)]) (f (s+u)) (X v u) φ
  have hv := (mem_timeContinuousImageGraph_iff hD S (R v) (X v)).mp (hx.1.2.1 v)
  have hb : k =ᵐ[τ[t-s]] b := by
    refine (hv.and (ae_restrict_mem measurableSet_Ioc)).mono fun u hu => ?_
    have hi := Ioc_subset_Icc_self hu.2
    have hu' := cirBandStep_trace hν hr ξ h hst hx.1 ha.2.1 ha.2.2 v ⟨u,hi⟩
    have hu₀ := hu.1
    change R v (clampTimeInterval hD u) = S (X v u) at hu₀
    rw [clampTimeInterval_apply_of_mem hD hi] at hu₀
    have hp' := hp (s+u) ⟨add_nonneg hs hi.1,(add_le_add_right hi.2 s).trans
      ((add_sub_cancel s t).le.trans ht)⟩
    have hu₁ : Z (s+u) v = S (X v u) := hu'.trans hu₀
    exact (congrArg (fun y : H => ∫ z, y z * (f (s+u) z.1 * Gen[(s+u)] φ z) ∂μ) hu₁.symm).trans
      (integral_cirPriceGammaLaw_pivot hν hr 0 hp'.1 hp'.2 (Z (s+u) v) (Gen[(s+u)] φ)).symm
  refine ⟨hc.1.congr hb,?_⟩
  let e := hc.2.choose
  have hy := hc.2.choose_spec.1
  let τ₁ : Icc (0 : ℝ) (t-s) := ⟨t-s,hD,le_rfl⟩
  have hz : Z t v = R v τ₁ := congrArg (fun M : Op => M v) hx.2
  have h₀ : ∀ᵐ z ∂μ, e 0 z = f s z.1 * φ z := by
    simpa only [add_zero] using hy 0 ⟨le_rfl,hD⟩
  have h₁ : ∀ᵐ z ∂μ, e (t-s) z = f t z.1 * φ z := by
    simpa only [add_sub_cancel] using hy (t-s) τ₁.prop
  have ps := hp s ⟨hs,hst.trans ht⟩
  have pt := hp t ⟨hs.trans hst,ht⟩
  have hobs := (inner_cirPriceGammaLaw_pivot hν hr 0 pt.1 pt.2 (Z t v) _ φ h₁).symm.trans
    (congrArg (fun y : H => ⟪y,e (t-s)⟫_ℝ) hz)
  exact (congrArg₂ (· - ·) hobs (inner_cirPriceGammaLaw_pivot hν hr 0 ps.1 ps.2 v _ φ h₀).symm).trans
    ((hc.2.choose_spec.2 τ₁).trans (integral_congr_ae hb))

end DufetelleMath.MathematicalFinance
