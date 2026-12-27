/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PositiveMomentAssembly
import LSV.Calibration.FluxEstimates.RegularisationAssembly

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

-- Exact §16.1(16.2) with common variance, including the sharper equal-q
-- bound as a separate consequence of the marginal term retained here.
theorem same_variance_stability (P Q : DensityData μ ν) (β r : ℝ)
    (hβ : 0<β) (hr : 1<r) (hv : P.v=Q.v)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hA : Integrable (fun z=>(P.v z)^r*(P.p z+Q.p z)) (μ.prod ν)) :
    (∫ z,|P.F z-Q.F z| ∂μ.prod ν)≤(∫ x,|P.q x-Q.q x| ∂μ)+
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*
      (∫ z,(P.v z)^r*(P.p z+Q.p z) ∂μ.prod ν)^(β/(r*(1+β)))*
      (∫ z,|P.p z-Q.p z| ∂μ.prod ν)^(β*(r-1)/(r*(1+β))) := by
  let θ := β/(1+β)
  let A := ∫ z,(P.v z)^r*(P.p z+Q.p z) ∂μ.prod ν
  let E := ∫ z,|P.p z-Q.p z| ∂μ.prod ν
  let D := ∫ z,|P.f z-Q.f z| ∂μ.prod ν
  have hEq : (fun z=>P.f z-Q.f z)=fun z=>P.v z*(P.p z-Q.p z) := by
    funext z; simp only [DensityData.f,← hv]; ring
  have h := weighted_difference_from_rmoment P.v P.p Q.p r hr P.mv P.ip Q.ip P.vpos
    (ae_of_all _ P.p0) (ae_of_all _ Q.p0) hA
  have hd : Integrable (fun z=>P.f z-Q.f z) (μ.prod ν) := by rw [hEq]; exact h.1
  have hDE : D ≤ A ^ (1 / r) * E ^ (1 - 1 / r) := by
    calc
      D = ∫ z, |P.v z * (P.p z - Q.p z)| ∂μ.prod ν :=
        integral_congr_ae (ae_of_all _ fun z => congrArg abs (congrFun hEq z))
      _ ≤ _ := h.2
  have hD0 : 0≤D := integral_nonneg (fun _=>abs_nonneg _)
  have hA0 : 0≤A := integral_nonneg (fun z=>mul_nonneg (Real.rpow_nonneg (P.vpos z).le _) (add_nonneg (P.p0 z) (Q.p0 z)))
  have hE0 : 0≤E := integral_nonneg (fun _=>abs_nonneg _)
  have hθ : 0≤θ := by dsimp [θ]; positivity
  have hh := Real.rpow_le_rpow hD0 hDE hθ
  rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hE0 _),
    ← Real.rpow_mul hA0,← Real.rpow_mul hE0] at hh
  have he1 : (1/r)*θ=β/(r*(1+β)) := by
    dsimp [θ]; field_simp [show r≠0 by linarith,show 1+β≠0 by positivity] <;> ring
  have he2 : (1-1/r)*θ=β*(r-1)/(r*(1+β)) := by
    dsimp [θ]; field_simp [show r≠0 by linarith,show 1+β≠0 by positivity] <;> ring
  rw [he1,he2] at hh
  have hc : 0≤2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β)) := by
    apply mul_nonneg (by norm_num) (Real.rpow_nonneg _ _)
    exact integral_nonneg (fun z=>mul_nonneg (Real.rpow_nonneg (P.vpos z).le _) (P.p0 z))
  have ht := quantitative_flux_stability P Q β hβ hB hd
  exact ht.trans (add_le_add (le_refl _) (by
    simpa only [mul_assoc, θ, D, A, E] using mul_le_mul_of_nonneg_left hh hc))

-- 16.2: explicitly replace the marginal term by the density error.
theorem same_variance_stability_density_error (P Q : DensityData μ ν) (β r : ℝ)
    (hβ : 0<β) (hr : 1<r) (hv : P.v=Q.v)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hA : Integrable (fun z=>(P.v z)^r*(P.p z+Q.p z)) (μ.prod ν)) :
    (∫ z,|P.F z-Q.F z| ∂μ.prod ν)≤(∫ z,|P.p z-Q.p z| ∂μ.prod ν)+
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*
      (∫ z,(P.v z)^r*(P.p z+Q.p z) ∂μ.prod ν)^(β/(r*(1+β)))*
      (∫ z,|P.p z-Q.p z| ∂μ.prod ν)^(β*(r-1)/(r*(1+β))) := by
  exact (same_variance_stability P Q β r hβ hr hv hB hA).trans
    (add_le_add (marginal_L1_le P Q) (le_refl _))

theorem same_variance_stability_equal_marginal (P Q : DensityData μ ν) (β r : ℝ)
    (hβ : 0<β) (hr : 1<r) (hv : P.v=Q.v) (hq : P.q =ᵐ[μ] Q.q)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hA : Integrable (fun z=>(P.v z)^r*(P.p z+Q.p z)) (μ.prod ν)) :
    (∫ z,|P.F z-Q.F z| ∂μ.prod ν)≤
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*
      (∫ z,(P.v z)^r*(P.p z+Q.p z) ∂μ.prod ν)^(β/(r*(1+β)))*
      (∫ z,|P.p z-Q.p z| ∂μ.prod ν)^(β*(r-1)/(r*(1+β))) := by
  have hh := same_variance_stability P Q β r hβ hr hv hB hA
  have hz : (fun x=>|P.q x-Q.q x|)=ᵐ[μ] (fun _=>0) := by
    filter_upwards [hq] with x hx; simp [hx]
  rw [integral_congr_ae hz,integral_zero,zero_add] at hh
  exact hh

-- Unit-mass mixed estimate; same theorem specializes to time mass |J|.
theorem mixed_flux_unit_mass (P Q : DensityData μ ν)
    (hp : (∫ z,P.p z ∂μ.prod ν)=1) (hq : (∫ z,Q.p z ∂μ.prod ν)=1) :
    (∫ z,|Real.sqrt (P.F z*P.p z)-Real.sqrt (Q.F z*Q.p z)| ∂μ.prod ν)≤
      Real.sqrt (∫ z,|P.F z-Q.F z| ∂μ.prod ν)+Real.sqrt (∫ z,|P.p z-Q.p z| ∂μ.prod ν) := by
  simpa only [hp,hq,Real.sqrt_one,mul_one,one_mul] using mixed_flux_finite_mass P Q

-- Final algebra of Prop 16.4, AFTER constructing Q from the true convolution.
-- Internal wrapper only: the public theorem must prove hd,hpBound,hfBound
-- and Q.section_integrable from the primitive weak derivative hypotheses.
theorem smoothing_flux_from_errors (P Q : DensityData μ ν) (β a b : ℝ)
    (hβ : 0<β) (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hd : Integrable (fun z=>P.f z-Q.f z) (μ.prod ν))
    (hpBound : (∫ z,|P.p z-Q.p z| ∂μ.prod ν)≤a)
    (hfBound : (∫ z,|P.f z-Q.f z| ∂μ.prod ν)≤b) :
    (∫ z,|P.F z-Q.F z| ∂μ.prod ν)≤a+
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*b^(β/(1+β)) := by
  have hq := (marginal_L1_le P Q).trans hpBound
  have hpow := Real.rpow_le_rpow (integral_nonneg (fun _=>abs_nonneg _)) hfBound
    (show 0≤β/(1+β) by positivity)
  have hc : 0≤2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β)) := by
    apply mul_nonneg (by norm_num) (Real.rpow_nonneg _ _)
    exact integral_nonneg (fun z=>mul_nonneg (Real.rpow_nonneg (P.vpos z).le _) (P.p0 z))
  exact (quantitative_flux_stability P Q β hβ hB hd).trans
    (add_le_add hq (mul_le_mul_of_nonneg_left hpow hc))
end
end LSV.FluxEstimates
