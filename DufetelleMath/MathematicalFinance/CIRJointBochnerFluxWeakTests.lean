/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceDerivative
import Foundations.Analysis.AlmostEveryClosedTests
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Simultaneous physical weak flux tests at almost every date. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "X" => cirFluxWeakTest hν hr j heavy

/-- The negative distributional price derivative of the compact normalized flux test. -/
noncomputable def cirFluxNegativePriceTest (φ : cirInteriorTests) : H →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_cirInteriorTest_neg_priceDerivative_div_density ν₀ hr j heavy φ).toLp
    (fun z => (-fderiv ℝ φ.val z (1,0))/cirEnergyDensity ν rate j heavy z))

/-- The negative derivative test is integration against the corresponding compact profile. -/
theorem cirFluxNegativePriceTest_apply (u : H) (φ : cirInteriorTests) :
    cirFluxNegativePriceTest hν hr j heavy φ u =
      -(∫ z, u z*(fderiv ℝ φ.val z (1,0)/cirEnergyDensity ν rate j heavy z) ∂μ) := by
  let e := memLp_cirInteriorTest_neg_priceDerivative_div_density ν₀ hr j heavy φ
  change ⟪e.toLp _,u⟫_ℝ = _
  rw [L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [e.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz,neg_div,neg_mul,mul_comm (fderiv ℝ φ.val z (1,0)/cirEnergyDensity ν rate j heavy z)]

local notation "D" => cirFluxNegativePriceTest hν hr j heavy

/-- Compact flux tests carried by the Bochner space enforce the weak derivative at common dates. -/
theorem cirBochnerFluxHasWeakPriceDerivative_of_tests
    (u v : F) (h : ∀ (C : (H × H) →L[ℝ] H),
      C = ContinuousLinearMap.fst ℝ H H ∨ C = ContinuousLinearMap.snd ℝ H H →
      ∀ φ : cirInteriorTests, ((X φ).comp C).compLpL 2 τ v = ((D φ).comp C).compLpL 2 τ u) :
    cirBochnerFluxHasWeakPriceDerivative j heavy u v := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology H := inferInstance
  have joint (C : (H × H) →L[ℝ] H)
      (hC : C = ContinuousLinearMap.fst ℝ H H ∨ C = ContinuousLinearMap.snd ℝ H H) :
      ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (C (u t)) (C (v t)) := by
    let L (φ : cirInteriorTests) := (X φ).comp C
    let R (φ : cirInteriorTests) := (D φ).comp C
    let S (φ : cirInteriorTests) : Set ((H × H) × (H × H)) := {z | L φ z.2 = R φ z.1}
    have hClosed (φ : cirInteriorTests) : IsClosed (S φ) :=
      isClosed_eq ((L φ).continuous.comp continuous_snd) ((R φ).continuous.comp continuous_fst)
    have hAE (φ : cirInteriorTests) : ∀ᵐ t ∂τ, (u t,v t) ∈ S φ := by
      filter_upwards [(L φ).coeFn_compLpL v,(R φ).coeFn_compLpL u] with t hv hu
      exact hv.symm.trans ((congrArg (fun z : Lp ℝ 2 τ => z t) (h C hC φ)).trans hu)
    filter_upwards [ae_forall_mem_of_isClosed (fun t => (u t,v t)) S hClosed hAE] with t ht
    intro φ
    have he : X φ (C (v t)) = D φ (C (u t)) := ht φ
    exact (cirFluxWeakTest_apply hν hr j heavy (C (v t)) φ).symm.trans
      (he.trans (cirFluxNegativePriceTest_apply hν hr j heavy (C (u t)) φ))
  filter_upwards [joint (ContinuousLinearMap.fst ℝ H H) (Or.inl rfl),
    joint (ContinuousLinearMap.snd ℝ H H) (Or.inr rfl)] with t h₁ h₂
  exact ⟨h₁,h₂⟩

end DufetelleMath.MathematicalFinance
