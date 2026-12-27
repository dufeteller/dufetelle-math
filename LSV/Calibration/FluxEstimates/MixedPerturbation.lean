/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.RegularisationAssembly
import LSV.Calibration.FluxEstimates.MixedRegularisation

open MeasureTheory Filter

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Changing density adds the usual mixed-flux stability terms. The separate
term for denominator regularisation on the perturbed density keeps the
improved exponent, even when the two densities differ. -/
theorem calibrated_mixed_perturbation_L1
    (P Q : DensityData μ ν) (ε s : ℝ)
    (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1)
    (hS : Integrable (Q.inverseBudget s) (μ.prod ν)) :
    (∫ z, |Real.sqrt (P.F z * P.p z) -
      Real.sqrt (Q.regFlux ε z * Q.p z)| ∂μ.prod ν) ≤
      Real.sqrt (∫ z, |P.F z - Q.F z| ∂μ.prod ν) *
        Real.sqrt (∫ z, P.p z ∂μ.prod ν) +
      Real.sqrt (∫ z, Q.p z ∂μ.prod ν) *
        Real.sqrt (∫ z, |P.p z - Q.p z| ∂μ.prod ν) +
      (ε / 2) ^ s * (∫ z, Q.inverseBudget s z ∂μ.prod ν) := by
  let U := fun z => Real.sqrt (P.F z * P.p z)
  let V := fun z => Real.sqrt (Q.F z * Q.p z)
  let W := fun z => Real.sqrt (Q.regFlux ε z * Q.p z)
  have hprod (f p : X × Y → ℝ)
      (hf : Integrable f (μ.prod ν)) (hp : Integrable p (μ.prod ν))
      (hf0 : ∀ z, 0 ≤ f z) (hp0 : ∀ z, 0 ≤ p z) :
      Integrable (fun z => Real.sqrt (f z * p z)) (μ.prod ν) := by
    simpa only [Real.sqrt_mul (hf0 _), Pi.mul_def] using
      (LSV.sqrt_memLp_two f hf (ae_of_all _ hf0)).integrable_mul
        (LSV.sqrt_memLp_two p hp (ae_of_all _ hp0))
  have hU : Integrable U (μ.prod ν) := hprod P.F P.p P.flux_data.1 P.ip P.F_nonneg P.p0
  have hV : Integrable V (μ.prod ν) := hprod Q.F Q.p Q.flux_data.1 Q.ip Q.F_nonneg Q.p0
  have hW : Integrable W (μ.prod ν) := hprod (Q.regFlux ε) Q.p
    (Q.regFlux_integrable ε hε) Q.ip (fun z => (Q.regFlux_between ε hε z).1) Q.p0
  have hUV : Integrable (fun z => |U z - V z|) (μ.prod ν) := (hU.sub hV).abs
  have hVW : Integrable (fun z => |V z - W z|) (μ.prod ν) := (hV.sub hW).abs
  have hUW : Integrable (fun z => |U z - W z|) (μ.prod ν) := (hU.sub hW).abs
  have htri : (∫ z, |U z - W z| ∂μ.prod ν) ≤
      ∫ z, |U z - V z| + |V z - W z| ∂μ.prod ν :=
    integral_mono hUW (hUV.add hVW) fun z => by
      change |U z - W z| ≤ |U z - V z| + |V z - W z|
      rw [show U z - W z = (U z - V z) + (V z - W z) by ring]
      exact abs_add_le _ _
  rw [integral_add hUV hVW] at htri
  have hreg : (∫ z, |V z - W z| ∂μ.prod ν) ≤
      (ε / 2) ^ s * (∫ z, Q.inverseBudget s z ∂μ.prod ν) := by
    calc
      _ = ∫ z, |Real.sqrt ((Q.f z / Q.M z.1) * Q.p z) -
          Real.sqrt ((Q.f z / (Q.M z.1 + ε)) * Q.p z)| ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards [Q.F_quotient, Q.regFlux_quotient ε hε] with z hF hR
        change |Real.sqrt (Q.F z * Q.p z) - Real.sqrt (Q.regFlux ε z * Q.p z)| = _
        rw [hF, hR]
      _ ≤ _ := calibrated_mixed_regularisation_L1 Q ε s hε.le hs hs1 hS
  exact htri.trans (add_le_add (mixed_flux_finite_mass P Q) hreg)

end

end LSV.FluxEstimates
