/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceGraph
import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative

/-! The horizontal energy component and the weak price derivative of the square-root fibre. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "L" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "U" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "c" => Real.sqrt (ν/rate)
local notation "ν₀" => zero_lt_one.trans hν
local notation "A" => cirFluxWeakTest hν hr j heavy

/-- At either weight, the weak price derivative of the square-root fibre is the
horizontal energy component, rescaled by the stationary parameters. -/
theorem cirSquareRootFibreHorizontal_weakTest (u : V) (a : H)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, ⟪a,S (c • X u) x⟫_ℝ*φ x) = -(∫ x, ⟪a,S (L u) x⟫_ℝ*deriv φ x) := by
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  exact weightedHilbertPriceSobolevGraph_weakTest hw (fun _ => Real.exp_pos _)
    (cirSquareRootFibrePriceGraphMap hν hr j heavy u) a φ hφ hφC

private noncomputable def sqrtFibreInteriorTest (φ : cirInteriorTests) : cirInteriorTests := by
  let f (z : ℝ × ℝ) := Real.sqrt z.2 * φ.val z
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport φ.val
    · have hp : 0 < z.2 := φ.prop.2.2 hz
      exact (contDiff_snd.contDiffAt.sqrt hp.ne').mul φ.prop.1.contDiffAt
    · have hN : (tsupport φ.val)ᶜ ∈ 𝓝 z := (isClosed_tsupport _).isOpen_compl.mem_nhds hz
      have he : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hN] with w hw
        exact (congrArg (Real.sqrt w.2 * ·) (image_eq_zero_of_notMem_tsupport hw)).trans (mul_zero _)
      exact contDiffAt_const.congr_of_eventuallyEq he
  exact ⟨f,hf,φ.prop.2.1.mul_left,tsupport_mul_subset_right.trans φ.prop.2.2⟩

private theorem sqrtFibre_testValue (v : V) (φ : cirInteriorTests) :
    A φ (L v) = cirPriceValueTest ν₀ hr j heavy (sqrtFibreInteriorTest φ) v := by
  change A φ (L v) = A (sqrtFibreInteriorTest φ) (U v)
  rw [cirFluxWeakTest_apply,cirFluxWeakTest_apply]
  apply integral_congr_ae
  filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v] with z hz
  change L v z * (φ.val z / _) = U v z * (Real.sqrt z.2 * φ.val z / _)
  rw [show L v z = Real.sqrt z.2 * U v z from hz]
  ring

private theorem sqrtFibre_testDerivative (u : V) (φ : cirInteriorTests) :
    A φ (c • X u) = cirPriceWeakDerivativeTest ν₀ hr j heavy (sqrtFibreInteriorTest φ) u := by
  let ψ := sqrtFibreInteriorTest φ
  change A φ (c • X u) = cirFluxNegativePriceTest hν hr j heavy ψ (U u)
  rw [cirFluxWeakTest_apply,cirFluxNegativePriceTest_apply,
    ← (cirClosedEnergyGraph_price_factor_weak_pairings ν₀ hr j heavy ψ u).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (X u),cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hs hz
  have hrz : 0 < rate*z.2/ν := div_pos (mul_pos hr hz) ν₀
  have he : Real.sqrt z.2 = c * Real.sqrt (rate*z.2/ν) := by
    rw [← Real.sqrt_mul (div_nonneg (ν₀).le hr.le),show ν/rate*(rate*z.2/ν) = z.2 by field_simp [hr.ne',(ν₀).ne']]
  let d := cirEnergyDensity ν rate j heavy z
  rw [hs,Pi.smul_apply,smul_eq_mul]
  change c * X u z * (φ.val z / d) =
    X u z * (Real.sqrt z.2 * φ.val z / (d * Real.sqrt (rate*z.2/ν)))
  rw [he,mul_right_comm c _ (φ.val z),mul_div_mul_right _ _ (Real.sqrt_pos.mpr hrz).ne']
  ring

/-- Consecutive weak price states identify the square-root observation of the next
state with the rescaled horizontal component of the preceding state in the full pivot. -/
theorem cirSquareRootFibre_eq_horizontal_of_weakTests (u v : V)
    (h : ∀ φ : cirInteriorTests, cirPriceValueTest ν₀ hr j heavy φ v =
      cirPriceWeakDerivativeTest ν₀ hr j heavy φ u) :
    L v = c • X u := by
  apply sub_eq_zero.mp
  apply cirScalarLp_eq_zero_of_weakTests hν hr j heavy
  intro φ
  rw [← cirFluxWeakTest_apply hν hr j heavy,map_sub,sqrtFibre_testValue,
    sqrtFibre_testDerivative,h,sub_self]

end DufetelleMath.MathematicalFinance
