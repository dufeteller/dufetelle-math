/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarUnitIntervalBound
import Foundations.Analysis.LocallyIntegrableWeightedPrice
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Compact

/-! The continuous price-band observation on a weighted weak Sobolev graph. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 μ : Type)

include hw hp in
private theorem ae_weightedPrice_to_volume {p : ℝ → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂volume, p x :=
  (withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')).ae_le h

include hw hp in
private theorem weightedPrice_test_integrable (u : H) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφC : HasCompactSupport φ) : Integrable (fun x => u x*φ x) :=
  (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp u)).integrable_smul_right_of_hasCompactSupport hφ hφC

include hw hp in
/-- The state and derivative belong to the same weighted price pivot and
satisfy the compact weak derivative identity. -/
noncomputable def weightedPriceSobolevGraph : Submodule ℝ (H × H) where
  carrier := {u | ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u.2 x*φ x) = -(∫ x, u.1 x*deriv φ x)}
  zero_mem' := by
    intro φ hφ _
    have hz : ∀ᵐ x ∂volume, (0 : H) x = 0 := ae_weightedPrice_to_volume hw hp (Lp.coeFn_zero ℝ 2 μ)
    have h₀ (f : ℝ → ℝ) : (∫ x, (0 : H) x*f x) = 0 :=
      integral_eq_zero_of_ae (hz.mono fun x hx => by change (0 : H) x*f x = 0; rw [hx,zero_mul])
    change (∫ x, (0 : H) x*φ x) = -(∫ x, (0 : H) x*deriv φ x)
    rw [h₀,h₀,neg_zero]
  add_mem' := by
    intro u v hu hv φ hφ hφC
    have hInt (f g : H) {a : ℝ → ℝ} (ha : Continuous a) (haC : HasCompactSupport a) :
        (∫ x, (f+g : H) x*a x) = (∫ x, f x*a x)+(∫ x, g x*a x) := by
      rw [← integral_add (weightedPrice_test_integrable hw hp f ha haC) (weightedPrice_test_integrable hw hp g ha haC)]
      exact integral_congr_ae ((ae_weightedPrice_to_volume hw hp (Lp.coeFn_add f g)).mono
        fun x hx => by
          change (f+g : H) x*a x = f x*a x+g x*a x
          rw [hx,Pi.add_apply,add_mul])
    have hd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    change (∫ x, (u.2+v.2 : H) x*φ x) = -(∫ x, (u.1+v.1 : H) x*deriv φ x)
    rw [hInt u.2 v.2 hφ.continuous hφC,hInt u.1 v.1 hd hφC.deriv,hu φ hφ hφC,hv φ hφ hφC,neg_add]
  smul_mem' := by
    intro a u hu φ hφ hφC
    have hInt (f : H) (g : ℝ → ℝ) : (∫ x, (a • f : H) x*g x) = a*(∫ x, f x*g x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((ae_weightedPrice_to_volume hw hp (Lp.coeFn_smul a f)).mono
        fun x hx => by
          change (a • f : H) x*g x = a*(f x*g x)
          rw [hx,Pi.smul_apply,smul_eq_mul,mul_assoc])
    change (∫ x, (a • u.2 : H) x*φ x) = -(∫ x, (a • u.1 : H) x*deriv φ x)
    rw [hInt,hInt,hu φ hφ hφC,mul_neg]

include hw in
private theorem weightedPrice_sqrt_integral_unit_le (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x) (u : H) :
    Real.sqrt (∫ x in a..(a+1), ‖u x‖^2) ≤ (Real.sqrt b)⁻¹*‖u‖ := by
  let m := volume.restrict (Ioc a (a+1))
  let q := ENNReal.ofReal b
  have hq : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hm : m ≤ q⁻¹ • μ := restrict_le_smul_priceDensity hw.measurable measurableSet_Ioc hb hB
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hq hm
  have hr := Lp.coeFn_LpToLpOfMeasureLeSMul hq hm u
  have hc : ‖R u‖^2 = ∫ x, ‖u x‖^2 ∂m := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (hr.mono fun x hx => by
      change R u x = u x at hx
      change ⟪R u x,R u x⟫_ℝ = ‖u x‖^2
      rw [hx,real_inner_self_eq_norm_sq])
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),← hc,Real.sqrt_sq (norm_nonneg (R u))]
  have hn := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) hq hm
  refine (R.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hn.trans_eq ?_) (norm_nonneg u))
  change (ENNReal.ofReal b)⁻¹.toReal ^ ((1 : ℝ≥0∞)/2).toReal = (Real.sqrt b)⁻¹
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le,← Real.sqrt_eq_rpow,Real.sqrt_inv]

/-- Restrict a weighted weak price state to its continuous representative
on a unit band. The operator norm depends only on the common weight floor. -/
theorem exists_weightedPriceSobolevBandOperator (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x) :
    ∃ R : weightedPriceSobolevGraph hw hp →L[ℝ] C(Icc a (a+1),ℝ), ‖R‖ ≤ 2*(Real.sqrt b)⁻¹ ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc a (a+1), R u ⟨x,hx⟩ = u.val.1 x := by
  let X := weightedPriceSobolevGraph hw hp
  have hE (u : X) := exists_weakScalar_unitIntervalBound (fun x => u.val.1 x) (fun x => u.val.2 x)
    (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp u.val.1))
    (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp u.val.2)) u.property
  let F (u : X) := (hE u).choose
  have hF (u : X) := (hE u).choose_spec
  have hCont (u : X) : Continuous (F u) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hI : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have he := ((hF u).2.1 (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)] at he
    exact he.continuousAt hI
  have hadd (u v : X) : F (u+v) = fun t => F u t+F v t := by
    apply ((hCont (u+v)).ae_eq_iff_eq volume ((hCont u).add (hCont v))).mp
    filter_upwards [(hF (u+v)).1,(hF u).1,(hF v).1,
      ae_weightedPrice_to_volume hw hp (Lp.coeFn_add u.val.1 v.val.1)] with t h₀ h₁ h₂ h₃
    exact h₀.symm.trans (h₃.trans (congrArg₂ (·+·) h₁ h₂))
  have hsmul (c : ℝ) (u : X) : F (c • u) = fun t => c*(F u t) := by
    apply ((hCont (c • u)).ae_eq_iff_eq volume (continuous_const.mul (hCont u))).mp
    filter_upwards [(hF (c • u)).1,(hF u).1,
      ae_weightedPrice_to_volume hw hp (Lp.coeFn_smul c u.val.1)] with t h₀ h₁ h₂
    exact h₀.symm.trans (h₂.trans (congrArg (fun r : ℝ => c*r) h₁))
  let L : X →ₗ[ℝ] C(Icc a (a+1),ℝ) :=
    { toFun := fun u => ⟨fun x => F u x,(hCont u).comp continuous_subtype_val⟩
      map_add' u v := by ext x; exact congrFun (hadd u v) x.val
      map_smul' c u := by ext x; exact congrFun (hsmul c u) x.val }
  let K := (Real.sqrt b)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg b)
  have hn (u : X) : ‖L u‖ ≤ (2*K)*‖u‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have hM (v : H) := memLp_restrict_of_priceDensity hw.measurable measurableSet_Ioc hb hB (Lp.memLp v)
    change ‖F u x‖ ≤ _
    refine ((hF u).2.2.2 a (hM u.val.1) (hM u.val.2) x x.property).trans ?_
    have h₁ : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
    have h₂ : ‖u.val.2‖ ≤ ‖u‖ := le_max_right _ _
    calc
      _ ≤ K*‖u.val.1‖+K*‖u.val.2‖ :=
        add_le_add (weightedPrice_sqrt_integral_unit_le hw a b hb hB _) (weightedPrice_sqrt_integral_unit_le hw a b hb hB _)
      _ ≤ K*‖u‖+K*‖u‖ := add_le_add (mul_le_mul_of_nonneg_left h₁ hK) (mul_le_mul_of_nonneg_left h₂ hK)
      _ = _ := by ring
  refine ⟨L.mkContinuous (2*K) hn,LinearMap.mkContinuous_norm_le _ (by positivity) _,?_⟩
  intro u
  exact ((hF u).1).mono (fun x hx _ => hx.symm)

end DufetelleMath.Analysis
