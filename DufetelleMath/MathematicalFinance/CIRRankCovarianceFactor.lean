/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankFluxPriceCenters
import DufetelleMath.MathematicalFinance.CIRFullProjectedRankSource
import DufetelleMath.MathematicalFinance.CIRLocalCovarianceFactor

/-! Isolating the covariance multiplier in the projected CIR rank currents. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 260000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

private theorem covarianceRankFlux_difference {μ : Measure (ℝ × ℝ)} (ν rate : ℝ)
    (F : Lp ℝ ⊤ μ → Lp ℝ ⊤ μ → Lp ℝ ⊤ μ → Lp ℝ 2 μ)
    (k kx : ℝ → ℝ)
    (hF : ∀ a b c, F a b c =ᵐ[μ] fun z =>
      (a z/2)*kx z.1*Real.sqrt (rate*z.2/ν) +
      (ν/2*c z)*k z.1*(Real.sqrt (rate*z.2/ν))⁻¹ +
      (b z-ν/2*c z)*k z.1*Real.sqrt (rate*z.2/ν))
    (a b c d : Lp ℝ ⊤ μ) :
    F a b c - F a b d = lpTopMultiplier μ 2 (c-d) (F 0 0 (oneLpTop μ)) := by
  let f := F 0 0 (oneLpTop μ)
  have he : lpTopMultiplier μ 2 (c-d) f =ᵐ[μ] fun z => (c-d) z * f z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable (c-d)) (ae_norm_le_Lp_top (c-d)) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (F a b c) (F a b d),hF a b c,hF a b d,he,Lp.coeFn_sub c d,
    hF 0 0 (oneLpTop μ),Lp.coeFn_zero ℝ ⊤ μ,oneLpTop_ae μ] with z h h₁ h₀ hc hcd hf hz ho
  change (0 : Lp ℝ ⊤ μ) z = 0 at hz
  change f z = _ at hf
  rw [h,Pi.sub_apply,h₁,h₀,hc,hcd,Pi.sub_apply,hf,hz,ho]
  ring

attribute [local instance] cirRankContinuousGraphGroup cirRankContinuousGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "V[" w "]" => (cirClosedEnergyGraph ν rate μ[w] : Type)
local notation "H[" w "]" => (Lp ℝ 2 μ[w] : Type)
local notation "B[" w "]" => (Lp ℝ ⊤ μ[w] : Type)
local notation "C" => ContinuousLinearMap.id ℝ V[false] - cirClosedConstantMeanLift hν hr j false
local notation "K" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "D" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- The nonlocal light current separates as a fixed input followed by covariance multiplication. -/
theorem cirLinearizedRankOneFlux_sub_covariance_apply (a b c d : B[false]) (u : V[false]) :
    cirLinearizedRankOneFlux hν hr j false a b c u - cirLinearizedRankOneFlux hν hr j false a b d u =
      lpTopMultiplier μ[false] 2 (c-d) (cirLinearizedRankOneFlux hν hr j false 0 0 (oneLpTop μ[false]) u) :=
  covarianceRankFlux_difference ν rate
    (fun α β γ => cirLinearizedRankOneFlux hν hr j false α β γ u) (K u) (D u)
    (fun α β γ => cirLinearizedRankOneFlux_coefficients_ae hν hr j false α β γ u) a b c d

/-- The heavy current is forced by the light state. Its covariance dependence is multiplicative. -/
theorem cirLightToHeavyPhysicalRankFlux_sub_covariance_apply (a b c d : B[true]) (u : V[false]) :
    cirLightToHeavyPhysicalRankFlux hν hr j a b c u - cirLightToHeavyPhysicalRankFlux hν hr j a b d u =
      lpTopMultiplier μ[true] 2 (c-d) (cirLightToHeavyPhysicalRankFlux hν hr j 0 0 (oneLpTop μ[true]) u) :=
  covarianceRankFlux_difference ν rate
    (fun α β γ => cirLightToHeavyPhysicalRankFlux hν hr j α β γ u) (K u) (D u)
    (fun α β γ => cirLightToHeavyPhysicalRankFlux_ae hν hr j α β γ u) a b c d

/-- The covariance input for the full light equation is the horizontal unit-covariance
rank current of the centered part of the state. -/
noncomputable def cirLightRankCovarianceFlux : V[false] →L[ℝ] H[false] :=
  (cirLinearizedRankOneFlux hν hr j false 0 0 (oneLpTop μ[false])).comp C

/-- The covariance input for the heavy equation is the corresponding heavy current,
also computed on the centered light state. -/
noncomputable def cirHeavyRankCovarianceFlux : V[false] →L[ℝ] H[true] :=
  (cirLightToHeavyPhysicalRankFlux hν hr j 0 0 (oneLpTop μ[true])).comp C

/-- The light rank source varies with covariance through a single multiplication. -/
theorem cirFullLightProjectedRankSource_sub_covariance (a b c d L : B[false]) :
    cirFullLightProjectedRankSource hν hr j a b c L - cirFullLightProjectedRankSource hν hr j a b d L =
      (cirCovarianceTest hν hr j false L).comp
        ((lpTopMultiplier μ[false] 2 (c-d)).comp (cirLightRankCovarianceFlux hν hr j)) := by
  let Q := cirCovarianceTest hν hr j false L
  let F := cirLinearizedRankOneFlux hν hr j false
  ext u v
  let g := C u
  change (Q (F a b c g) v + ⟪(0 : H[false]),0⟫_ℝ) - (Q (F a b d g) v + ⟪(0 : H[false]),0⟫_ℝ) =
    Q (lpTopMultiplier μ[false] 2 (c-d) (F 0 0 (oneLpTop μ[false]) g)) v
  have he := cirLinearizedRankOneFlux_sub_covariance_apply hν hr j a b c d g
  exact (add_sub_add_right_eq_sub _ _ _).trans
    ((congrArg (fun y => y v) (map_sub Q (F a b c g) (F a b d g))).symm.trans
      (congrArg (fun y => Q y v) he))

/-- The covariance contribution to the projected light source relative to zero covariance. -/
theorem cirFullLightProjectedRankSource_sub_zero_covariance (a b c L : B[false]) :
    cirFullLightProjectedRankSource hν hr j a b c L - cirFullLightProjectedRankSource hν hr j a b 0 L =
      (cirCovarianceTest hν hr j false L).comp
        ((lpTopMultiplier μ[false] 2 c).comp (cirLightRankCovarianceFlux hν hr j)) := by
  rw [cirFullLightProjectedRankSource_sub_covariance,sub_zero]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- The heavy rank load factors through the heavy pivot, with light input. -/
theorem cirFullHeavyProjectedRankSource_sub_covariance (a b c d L : B[true]) :
    cirFullHeavyProjectedRankSource hν hr j a b c L - cirFullHeavyProjectedRankSource hν hr j a b d L =
      (cirCovarianceTest hν hr j true L).comp
        ((lpTopMultiplier μ[true] 2 (c-d)).comp (cirHeavyRankCovarianceFlux hν hr j)) := by
  let Q := cirCovarianceTest hν hr j true L
  let F := cirLightToHeavyPhysicalRankFlux hν hr j
  ext u v
  let g := C u
  change Q (F a b c g) v - Q (F a b d g) v =
    Q (lpTopMultiplier μ[true] 2 (c-d) (F 0 0 (oneLpTop μ[true]) g)) v
  have he := cirLightToHeavyPhysicalRankFlux_sub_covariance_apply hν hr j a b c d g
  exact (congrArg (fun y => y v) (map_sub Q (F a b c g) (F a b d g))).symm.trans
    (congrArg (fun y => Q y v) he)

/-- The covariance contribution to the projected heavy source relative to zero covariance. -/
theorem cirFullHeavyProjectedRankSource_sub_zero_covariance (a b c L : B[true]) :
    cirFullHeavyProjectedRankSource hν hr j a b c L - cirFullHeavyProjectedRankSource hν hr j a b 0 L =
      (cirCovarianceTest hν hr j true L).comp
        ((lpTopMultiplier μ[true] 2 c).comp (cirHeavyRankCovarianceFlux hν hr j)) := by
  rw [cirFullHeavyProjectedRankSource_sub_covariance,sub_zero]

end DufetelleMath.MathematicalFinance
