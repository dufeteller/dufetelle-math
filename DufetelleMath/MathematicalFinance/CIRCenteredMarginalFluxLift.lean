/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import DufetelleMath.MathematicalFinance.CIRCenteredFluxBounds
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import DufetelleMath.MathematicalFinance.CIRConstantPriceGraph

/-! The centered normalized remainder of the scalar marginal current. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "H₂" => (Lp ℝ 2 μe : Type)

/-- The factor-constant marginal produces a centered price current,
normalized by the square root of the factor weight. -/
noncomputable def cirCenteredMarginalFluxLift : H →L[ℝ] H₂ :=
  cirRankOneFactorLift hν hr j heavy false-cirRankOneFactorLift hν hr j heavy true

/-- The factor profile is the difference of the root and inverse-root
lifts, with the original-gamma mean removed in the unnormalized current. -/
theorem cirCenteredMarginalFluxLift_ae (g : H) :
    cirCenteredMarginalFluxLift hν hr j heavy g =ᵐ[μe] fun z =>
      g z.1*(Real.sqrt (rate*z.2/ν)-(Real.sqrt (rate*z.2/ν))⁻¹) := by
  let R := cirRankOneFactorLift hν hr j heavy false g
  let I := cirRankOneFactorLift hν hr j heavy true g
  filter_upwards [Lp.coeFn_sub R I,cirRankOneFactorLift_ae hν hr j heavy false g,
    cirRankOneFactorLift_ae hν hr j heavy true g] with z h hR hI
  change (R-I : H₂) z = _
  rw [h,Pi.sub_apply,hR,hI]
  simp [mul_sub]

/-- The centered normalized marginal current uses the exact factor cost
at either stationary weight, uniformly in the price band. -/
theorem norm_cirCenteredMarginalFluxLift_le :
    ‖cirCenteredMarginalFluxLift hν hr j heavy‖ ≤
      Real.sqrt (1/(ν-1)+(if heavy then 1/rate else 0)) := by
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (fun y => ENNReal.ofReal (σ y))
  let m (y : ℝ) := rate*y/ν
  let k (y : ℝ) := Real.sqrt (m y)-(Real.sqrt (m y))⁻¹
  let K (y : ℝ) := (m y-1)^2/m y
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  have hk : MemLp k 2 η :=
    (cirRankOneFactorProfiles_memLp hν hr heavy).1.sub (cirRankOneFactorProfiles_memLp hν hr heavy).2
  have e : cirCenteredMarginalFluxLift hν hr j heavy = productL2TensorRight w hk := by
    ext1 g
    apply Lp.ext
    exact (cirCenteredMarginalFluxLift_ae hν hr j heavy g).trans (productL2TensorRight_ae w hk g).symm
  have hγ : ∀ᵐ y ∂γ, 0 < m y := by
    let _ : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hy₀
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hy₀.symm)) (lt_trans zero_lt_one hν)
  have hη : ∀ᵐ y ∂η, 0 < m y := (withDensity_absolutelyContinuous γ _).ae_le hγ
  have he : (fun y => (k y)^2) =ᵐ[η] K :=
    hη.mono fun y hy => by
      have hs : 0 < Real.sqrt (m y) := Real.sqrt_pos.mpr hy
      have hs₂ : (Real.sqrt (m y))^2 = m y := Real.sq_sqrt hy.le
      change (Real.sqrt (m y)-(Real.sqrt (m y))⁻¹)^2 = (m y-1)^2/m y
      rw [show (Real.sqrt (m y)-(Real.sqrt (m y))⁻¹) =
          ((Real.sqrt (m y))^2-1)/Real.sqrt (m y) by field_simp [hs.ne']]
      rw [div_pow,hs₂]
  have hσ : Measurable σ := by
    cases heavy <;> simp [σ] <;> fun_prop
  obtain ⟨_,hLight,_,hHeavy⟩ := integral_gammaMeasure_marginalLiftKernel_moments hν hr
  have hCost : (∫ y, K y ∂η) = 1/(ν-1)+(if heavy then 1/rate else 0) := by
    change (∫ y, K y ∂γ.withDensity _) = _
    change (∫ y, K y ∂γ.withDensity (fun y => (Real.toNNReal (σ y) : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hσ.real_toNNReal K]
    have eq : (fun y => Real.toNNReal (σ y) • K y) =ᵐ[γ] fun y => σ y*K y := by
      filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
      have hpos : 0 ≤ σ y := by cases heavy <;> simp [σ] <;> linarith
      rw [NNReal.smul_def,Real.coe_toNNReal _ hpos,smul_eq_mul]
    rw [integral_congr_ae eq]
    cases heavy
    · simpa [σ] using hLight
    · simpa [σ] using hHeavy
  have hn : ‖hk.toLp k‖^2 = ∫ y, (k y)^2 ∂η := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with y hy
    rw [Real.inner_apply,hy,pow_two]
  have hroot : ‖hk.toLp k‖ = Real.sqrt (1/(ν-1)+(if heavy then 1/rate else 0)) := by
    rw [← hCost,← integral_congr_ae he,← hn,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [e,← hroot]
  exact norm_productL2TensorRight_le w hk

end DufetelleMath.MathematicalFinance
