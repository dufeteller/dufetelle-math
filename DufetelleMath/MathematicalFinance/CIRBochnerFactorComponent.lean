/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMultiplierWeakPrice
import DufetelleMath.MathematicalFinance.CIRVerticalGradientWeakPrice
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentWeakTests
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Foundations.MeasureTheory.BochnerL2Multiplier

/-! Factor multipliers on physical energy paths and their weak price derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirVariableMomentGraphGroup cirVariableMomentGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirPriceValueTest ν₀ hr j heavy
local notation "D" => cirPriceWeakDerivativeTest ν₀ hr j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "Q[" i "]" => cirClosedEnergyGraph_hardyMul hν hr j heavy i

/-- Distributional commutation of either closed Hardy map with the price derivative. -/
theorem cirHardy_hasWeakPriceDerivative (inverse : Bool) (u v : V)
    (h : ∀ φ : cirInteriorTests, X φ v = D φ u) :
    cirFluxHasWeakPriceDerivative j heavy (Q[inverse] u) (Q[inverse] v) := by
  have hp : cirFluxHasWeakPriceDerivative j heavy (S u) (S v) := by
    intro φ
    have e : cirFluxWeakTest hν hr j heavy φ (S v) =
        cirFluxNegativePriceTest hν hr j heavy φ (S u) := h φ
    rw [cirFluxWeakTest_apply,cirFluxNegativePriceTest_apply] at e
    exact e
  have hs : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun y hy =>
    (contDiffAt_id.sqrt (ne_of_gt hy)).contDiffWithinAt
  have ha : ContDiffOn ℝ ∞ (fun y => if inverse then (Real.sqrt y)⁻¹ else Real.sqrt y) (Ioi 0) := by
    cases inverse
    · exact hs
    · exact hs.inv (fun y hy => (Real.sqrt_pos.mpr hy).ne')
  exact cirFluxHasWeakPriceDerivative_factorMul hν hr j heavy _ ha hp
    (cirClosedEnergyGraph_hardyMul_ae hν hr j heavy inverse u)
    (cirClosedEnergyGraph_hardyMul_ae hν hr j heavy inverse v)

/-- An energy coordinate commuting with the weak price derivative remains so
after multiplication by a bounded factor field continuous pointwise in time. -/
theorem exists_cirBochnerFactorComponent (hT : 0 ≤ T) (A : V →L[ℝ] H)
    (hA : ∀ u v : V, (∀ φ : cirInteriorTests, X φ v = D φ u) →
      cirFluxHasWeakPriceDerivative j heavy (A u) (A v))
    (a : Θ → ℝ → ℝ) (hs : ∀ t, ContDiffOn ℝ ∞ (a t) (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t y, 0 < y → ‖a t y‖ ≤ C) (hc : ∀ y, 0 < y → Continuous (fun t => a t y)) :
    ∃ F : Lp V 2 τ →L[ℝ] Lp H 2 τ, ‖F‖ ≤ C*‖A‖ ∧
      (∀ u, ∀ᵐ t ∂τ, F u t =ᵐ[μ] fun z => a (projIcc 0 T hT t) z.2 * A (u t) z) ∧
      ∀ u v, (∀ φ : cirInteriorTests, (X φ).compLpL 2 τ v = (D φ).compLpL 2 τ u) →
        ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (F u t) (F v t) := by
  let b := fun (t : Θ) (z : ℝ × ℝ) => a t z.2
  have hy : ∀ᵐ z ∂μ, 0 < z.2 := cirEnergyMeasure_ae_factor_pos hν j heavy
  have hm (t : Θ) : AEStronglyMeasurable (b t) μ := by
    have ho : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
    have h : ContinuousOn (b t) {z : ℝ × ℝ | 0 < z.2} :=
      (hs t).continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz)
    exact (h.aestronglyMeasurable ho.measurableSet).mono_measure
      (le_of_eq (Measure.restrict_eq_self_of_ae_mem hy).symm)
  have ht : AEStronglyMeasurable (projIcc 0 T hT) τ := continuous_projIcc.aestronglyMeasurable
  have hM := exists_bochnerL2Multiplier_of_ae_continuous hm
    (fun t => hy.mono fun z hz => hb t z.2 hz) (hy.mono fun z hz => hc z.2 hz) hC ht
  refine hM.elim fun M hM' => ?_
  let F := M.comp (A.compLpL 2 τ)
  have he (u) : ∀ᵐ t ∂τ, F u t =ᵐ[μ] fun z => a (projIcc 0 T hT t) z.2 * A (u t) z := by
    filter_upwards [hM'.2 (A.compLpL 2 τ u), A.coeFn_compLpL u] with t ht ht'
    exact ht.trans (Eventually.of_forall fun z => congrArg (fun w : H => b (projIcc 0 T hT t) z * w z) ht')
  refine ⟨F,(M.opNorm_comp_le _).trans (mul_le_mul hM'.1 A.norm_compLpL_le
    (norm_nonneg _) hC), he, fun u v h => ?_⟩
  filter_upwards [he u,he v,cirBochnerPriceWeakTests_joint_ae hν hr j heavy u v h] with t hu hv h'
  exact cirFluxHasWeakPriceDerivative_factorMul hν hr j heavy _ (hs _)
    (hA _ _ h') hu hv

end DufetelleMath.MathematicalFinance
