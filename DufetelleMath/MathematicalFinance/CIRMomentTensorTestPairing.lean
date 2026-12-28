/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalFluxMaps
import DufetelleMath.MathematicalFinance.CIRPriceShiftWeakPairings
import Foundations.MeasureTheory.ProductL2TensorAdjoint

/-! Project compact price tests to the original-gamma factor moment. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "w" => cirPriceBandWeight j
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- The weak price test of a factor moment can be written as a test of the joint
physical state with ordinary price measure and the original gamma law. -/
theorem integral_cirClosedEnergyFactorMoment_priceTest {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (u : V) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφC : HasCompactSupport φ) :
    (∫ x, cirClosedEnergyFactorMoment hν hr j heavy hψ 0 u x*φ x) =
      ∫ z : ℝ × ℝ, S u z*(φ z.1*ψ z.2) ∂(volume.prod γ) := by
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  let _ : IsLocallyFiniteMeasure ω := IsLocallyFiniteMeasure.withDensity_ofReal hw
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hμ : (ω).prod γ ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  let F := R (S u)
  let p (x : ℝ) := φ x/w x
  have hc : Continuous p := hφ.div hw (fun x => (hp x).ne')
  have hs : HasCompactSupport p := hφC.mono' fun x hx =>
    subset_tsupport _ (fun h => hx (by simp [p,show φ x = 0 from h]))
  let hpLp : MemLp p 2 ω := hc.memLp_of_hasCompactSupport hs
  let A := hpLp.toLp p
  let P := productL2TensorRight ω hψ A
  let M := productL2FactorPairing ω hψ F
  have wM : Measurable (ENNReal.ofReal ∘ w) := hw.measurable.ennreal_ofReal
  have hPrice : (∫ x, M x*φ x) = ∫ x, M x*p x ∂ω := by
    rw [integral_withDensity_eq_integral_toReal_smul wM (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change M x*φ x = (ENNReal.ofReal (w x)).toReal*(M x*(φ x/w x))
      rw [ENNReal.toReal_ofReal (hp x).le]
      field_simp [(hp x).ne']
  have hPair : (∫ x, M x*p x ∂ω) = ∫ z, F z*P z ∂(ω).prod γ := by
    calc
      _ = ∫ x, M x*A x ∂ω := integral_congr_ae (hpLp.coeFn_toLp.mono fun x hx => congrArg (M x* ·) hx.symm)
      _ = ⟪M,A⟫_ℝ := by simp only [L2.inner_def,Real.inner_apply,mul_comm]
      _ = ⟪F,P⟫_ℝ := (inner_productL2TensorRight_eq_factorPairing ω hψ F A).symm
      _ = _ := by simp only [L2.inner_def,Real.inner_apply,mul_comm]
  have hf : F =ᵐ[(ω).prod γ] S u := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ (S u)
  have hA : ∀ᵐ z ∂(ω).prod γ, A z.1 = p z.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := γ)).ae_eq_comp hpLp.coeFn_toLp
  have hNorm : (∫ z, F z*P z ∂(ω).prod γ) = ∫ z, S u z*(p z.1*ψ z.2) ∂(ω).prod γ := by
    apply integral_congr_ae
    filter_upwards [hf,productL2TensorRight_ae ω hψ A,hA] with z hf' hp' ha'
    change P z = A z.1*ψ z.2 at hp'
    rw [hf',hp',ha']
  have hUnweight : (∫ z, S u z*(p z.1*ψ z.2) ∂(ω).prod γ) =
      ∫ z : ℝ × ℝ, S u z*(φ z.1*ψ z.2) ∂(volume.prod γ) := by
    rw [prod_withDensity_left wM]
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (w z.1)) := wM.comp measurable_fst
    have hh := integral_withDensity_eq_integral_toReal_smul («μ» := (volume : Measure ℝ).prod γ)
      hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun z => S u z*(p z.1*ψ z.2))
    refine hh.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show (ENNReal.ofReal (w z.1)).toReal*(S u z*((φ z.1/w z.1)*ψ z.2)) =
      S u z*(φ z.1*ψ z.2)
    rw [ENNReal.toReal_ofReal (hp z.1).le]
    field_simp [(hp z.1).ne']
  exact hPrice.trans (hPair.trans (hNorm.trans hUnweight))


/-- A compact factor-weighted test is an ordinary planar pairing against
its original gamma density, with no energy weight left in the integral. -/
theorem integral_cirClosedEnergyFactorMoment_gammaDensity {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (u : V) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφC : HasCompactSupport φ) :
    (∫ x, cirClosedEnergyFactorMoment hν hr j heavy hψ 0 u x*φ x) =
      ∫ z : ℝ × ℝ, S u z*(φ z.1*(ψ z.2*gammaPDFReal ν rate z.2)) := by
  rw [integral_cirClosedEnergyFactorMoment_priceTest hν hr j heavy hψ u hφ hφC]
  change (∫ z : ℝ × ℝ, S u z*(φ z.1*ψ z.2) ∂(volume.prod (volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))))) = _
  have hm := (measurable_gammaPDFReal ν rate).ennreal_ofReal
  rw [prod_withDensity_right hm]
  have hMeas : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (gammaPDFReal ν rate z.2)) := hm.comp measurable_snd
  have hh := integral_withDensity_eq_integral_toReal_smul («μ» := (volume : Measure ℝ).prod (volume : Measure ℝ))
    hMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun z => S u z*(φ z.1*ψ z.2))
  refine hh.trans ?_
  rw [← Measure.volume_eq_prod]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (ENNReal.ofReal (gammaPDFReal ν rate z.2)).toReal*(S u z*(φ z.1*ψ z.2)) = _
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ν₀ hr _)]
    ring

end DufetelleMath.MathematicalFinance
