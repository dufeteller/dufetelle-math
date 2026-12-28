/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalGardingPerturbation
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMultiplierBounds
import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients

/-! The physical recalibration multipliers preserve the local CIR Gårding estimate. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirRelativeGardingGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRelativeGardingGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- The current of the recalibrated coefficient `a R` has the extra term
`a R_x / 2`, with the same price logarithmic score. -/
theorem cirFrozenRelativePriceCurrent (a R : ℝ → ℝ) {x da dR L : ℝ}
    (ha : HasDerivAt a da x) (hR : HasDerivAt R dR x) :
    (deriv (fun y => a y*R y) x+(1+L)*(a x*R x))/2 = ((da+(1+L)*a x)/2)*R x+(a x/2)*dR := by
  rw [(ha.fun_mul hR).deriv]
  ring

omit [IsLocallyFiniteMeasure μ] in
/-- The local physical coefficients at the recalibrated profile are within
`M (5 ε + 7 δ/2)` of their reference classes when the relative multipliers
have the indicated size and price-derivative envelopes. -/
theorem norm_cirFrozenRelativeCoefficient_sub_le (b₀ b₁ : B × B × B) {M ε δ : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M)
    (R Rx P : ℝ × ℝ → ℝ)
    (hR : ∀ᵐ z ∂μ, |R z-1| ≤ 5*ε ∧ |Rx z| ≤ 7*δ ∧ |P z-1| ≤ 5*ε)
    (hPhysical : ∀ᵐ z ∂μ, b₁.1 z = b₀.1 z*R z ∧
      b₁.2.1 z = b₀.2.1 z*R z+(b₀.1 z/2)*Rx z ∧ b₁.2.2 z = b₀.2.2 z*P z) :
    ‖b₁-b₀‖ ≤ M*(5*ε+7*δ/2) := by
  have ha : ‖b₀.1‖ ≤ M := (norm_fst_le b₀).trans hb
  have hD : ‖b₀.2.1‖ ≤ M := (norm_fst_le b₀.2).trans ((norm_snd_le b₀).trans hb)
  have hc : ‖b₀.2.2‖ ≤ M := (norm_snd_le b₀.2).trans ((norm_snd_le b₀).trans hb)
  have hm : 0 ≤ M*(5*ε+7*δ/2) := by positivity
  have hLow : M*(5*ε) ≤ M*(5*ε+7*δ/2) := mul_le_mul_of_nonneg_left (by linarith) hM
  have h₁ : ‖b₁.1-b₀.1‖ ≤ M*(5*ε+7*δ/2) := by
    refine cirCoefficient_norm_le_of_ae j heavy hm _ ?_
    filter_upwards [Lp.coeFn_sub b₁.1 b₀.1,ae_norm_le_Lp_top b₀.1,hR,hPhysical] with z hs hz hp hval
    rw [hs,Pi.sub_apply,hval.1,show b₀.1 z*R z-b₀.1 z = b₀.1 z*(R z-1) by ring,norm_mul]
    exact (mul_le_mul (hz.trans ha) hp.1 (abs_nonneg _) hM).trans hLow
  have h₂ : ‖b₁.2.1-b₀.2.1‖ ≤ M*(5*ε+7*δ/2) := by
    refine cirCoefficient_norm_le_of_ae j heavy hm _ ?_
    filter_upwards [Lp.coeFn_sub b₁.2.1 b₀.2.1,ae_norm_le_Lp_top b₀.2.1,
      ae_norm_le_Lp_top b₀.1,hR,hPhysical] with z hs hz hd hp hval
    rw [hs,Pi.sub_apply,hval.2.1,show b₀.2.1 z*R z+b₀.1 z/2*Rx z-b₀.2.1 z =
      b₀.2.1 z*(R z-1)+b₀.1 z/2*Rx z by ring]
    calc
      _ ≤ ‖b₀.2.1 z*(R z-1)‖+‖b₀.1 z/2*Rx z‖ := norm_add_le _ _
      _ ≤ M*(5*ε)+(M/2)*(7*δ) := by
        rw [norm_mul,norm_mul,norm_div,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add (mul_le_mul (hz.trans hD) hp.1 (abs_nonneg _) hM)
          (mul_le_mul (div_le_div_of_nonneg_right (hd.trans ha) (by norm_num)) hp.2.1
            (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have h₃ : ‖b₁.2.2-b₀.2.2‖ ≤ M*(5*ε+7*δ/2) := by
    refine cirCoefficient_norm_le_of_ae j heavy hm _ ?_
    filter_upwards [Lp.coeFn_sub b₁.2.2 b₀.2.2,ae_norm_le_Lp_top b₀.2.2,hR,hPhysical] with z hs hz hp hval
    rw [hs,Pi.sub_apply,hval.2.2,show b₀.2.2 z*P z-b₀.2.2 z = b₀.2.2 z*(P z-1) by ring,norm_mul]
    exact (mul_le_mul (hz.trans hc) hp.2.2 (abs_nonneg _) hM).trans hLow
  exact max_le h₁ (max_le h₂ h₃)

/-- A frozen physical price and covariance recalibration preserves at least half the
reference Gårding margin under the explicit relative-multiplier perturbation budget. -/
theorem cirLocalSpatialForm_garding_of_relative_coefficients
    (b₀ b₁ : B × B × B) (L σ q : B) {M ε δ κ β : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L‖ ≤ M)
    (R Rx P : ℝ × ℝ → ℝ)
    (hR : ∀ᵐ z ∂μ, |R z-1| ≤ 5*ε ∧ |Rx z| ≤ 7*δ ∧ |P z-1| ≤ 5*ε)
    (hPhysical : ∀ᵐ z ∂μ, b₁.1 z = b₀.1 z*R z ∧
      b₁.2.1 z = b₀.2.1 z*R z+(b₀.1 z/2)*Rx z ∧ b₁.2.2 z = b₀.2.2 z*P z)
    (hsmall : cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
      (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) M*(M*(5*ε+7*δ/2)) ≤ κ/2)
    (hG : ∀ u : V, κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy b₀.1 b₀.2.1 b₀.2.2 L σ q u u+β*‖S u‖^2)
    (u : V) : κ/2*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L σ q u u+β*‖S u‖^2 := by
  let η := M*(5*ε+7*δ/2)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hb₁ : ‖b₁-b₀‖ ≤ η := norm_cirFrozenRelativeCoefficient_sub_le j heavy b₀ b₁ hM hε hδ hb R Rx P hR hPhysical
  have hDiff (f : B) : ‖f-f‖ ≤ η := by simpa only [sub_self,norm_zero] using hη
  exact cirLocalSpatialForm_garding_of_coefficient_perturbation hν hr ξ j heavy b₀ b₁ L L σ σ q q
    hM hη hb hL hb₁ (hDiff L) (hDiff σ) (hDiff q) hsmall hG u

end DufetelleMath.MathematicalFinance
