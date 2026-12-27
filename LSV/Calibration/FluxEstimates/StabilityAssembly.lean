/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PrimitiveFlux
import LSV.Calibration.FluxEstimates.FibreStability
import LSV.Calibration.FluxEstimates.GeometricBounds
import LSV.Calibration.FluxEstimates.Regularisation
import Foundations.MeasureTheory.MixedDensityConvergence

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

-- Full pointwise estimate, including unequal/zero marginal fibres.
theorem fibre_stability_ae (P Q : DensityData μ ν) :
    ∀ᵐ x ∂μ, (∫ y,|P.F (x,y)-Q.F (x,y)| ∂ν) ≤
      |P.q x-Q.q x| +2*min (P.q x) ((∫ y,|P.f (x,y)-Q.f (x,y)| ∂ν)/P.M x) := by
  filter_upwards [P.fibre_data,Q.fibre_data,P.flux_data.1.prod_right_ae,
    Q.flux_data.1.prod_right_ae,P.flux_data.2.1,Q.flux_data.2.1] with x hp hq hP hQ hmP hmQ
  have hD : 0 ≤ ∫ y,|P.f (x,y)-Q.f (x,y)| ∂ν := integral_nonneg (fun _=>abs_nonneg _)
  have hmin : 0 ≤ min (P.q x) ((∫ y,|P.f (x,y)-Q.f (x,y)| ∂ν)/P.M x) :=
    le_min (P.q_nonneg x) (div_nonneg hD (P.M_pos x).le)
  by_cases h₁ : 0 < P.q x
  · by_cases h₂ : 0 < Q.q x
    · have hA:=hp.2 h₁
      have hB:=hq.2 h₂
      simp only [DensityData.F, sectionFlux, DensityData.M,
        ite_eq_left (And.intro h₁ hA), ite_eq_left (And.intro h₂ hB)]
      unfold DensityData.A
      exact good_fibre_L1 ν (fun y=>P.f (x,y)) (fun y=>Q.f (x,y)) (P.q x) (Q.q x) h₁ h₂
          hp.1 hq.1 (fun y=>P.f_nonneg (x,y)) (fun y=>Q.f_nonneg (x,y)) hA hB
    · have hz : Q.q x=0 := le_antisymm (le_of_not_gt h₂) (Q.q_nonneg x)
      have he : (fun y=>|P.F (x,y)-Q.F (x,y)|)=(fun y=>P.F (x,y)) := by
        funext y
        have hzero : Q.F (x,y)=0 := by simp [DensityData.F,sectionFlux,h₂]
        rw [hzero,sub_zero,abs_of_nonneg (P.F_nonneg (x,y))]
      rw [he,hmP,hz,sub_zero,abs_of_nonneg (P.q_nonneg x)]
      linarith
  · have hz : P.q x=0 := le_antisymm (le_of_not_gt h₁) (P.q_nonneg x)
    have he : (fun y=>|P.F (x,y)-Q.F (x,y)|)=(fun y=>Q.F (x,y)) := by
      funext y
      have hzero : P.F (x,y)=0 := by simp [DensityData.F,sectionFlux,h₁]
      rw [hzero,zero_sub,abs_neg,abs_of_nonneg (Q.F_nonneg (x,y))]
    rw [he, hmQ, hz, zero_sub, abs_neg, abs_of_nonneg (Q.q_nonneg x),
      min_eq_left (div_nonneg hD (P.M_pos x).le), mul_zero, add_zero]

-- Theorem 16.1a (finite masses, hence also the unnormalized time cylinder).
-- Inputs contain ONLY primitive density data, an inverse moment and an
-- integrable difference of weighted densities. No global numerator L1.
theorem quantitative_flux_stability (P Q : DensityData μ ν) (β : ℝ) (hβ : 0 < β)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hd : Integrable (fun z=>P.f z-Q.f z) (μ.prod ν)) :
    (∫ z,|P.F z-Q.F z| ∂μ.prod ν) ≤ (∫ x,|P.q x-Q.q x| ∂μ)+
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*
        (∫ z,|P.f z-Q.f z| ∂μ.prod ν)^(β/(1+β)) := by
  let θ := β/(1+β)
  let D := fun x=>∫ y,|P.f (x,y)-Q.f (x,y)| ∂ν
  let E := fun x=>P.q x*(P.M x)^(-β)
  let R := fun x=>|P.q x-Q.q x|
  let G := fun x=>(D x)^θ*(E x)^(1-θ)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; exact (exponent_positive β hβ).2
  have hD := hd.abs.integral_prod_left
  have hE := (P.inverse_budget β hβ hB).1
  have hD0 : ∀ᵐ x ∂μ,0≤D x := ae_of_all _ (fun x=>integral_nonneg (fun _=>abs_nonneg _))
  have hE0 : ∀ᵐ x ∂μ,0≤E x := ae_of_all _ (fun x=>mul_nonneg (P.q_nonneg x) (Real.rpow_nonneg (P.M_pos x).le _))
  have hG : Integrable G μ := LSV.integrable_weighted_geometric_mean D E θ hθ.le hθ1.le hD hE hD0 hE0
  have hR : Integrable R μ := (P.q_integrable.sub Q.q_integrable).abs
  have hF : Integrable (fun z => |P.F z - Q.F z|) (μ.prod ν) :=
    (P.flux_data.1.sub Q.flux_data.1).abs
  have hpoint : ∀ᵐ x ∂μ,(∫ y,|P.F (x,y)-Q.F (x,y)| ∂ν) ≤ R x+2*G x := by
    filter_upwards [fibre_stability_ae P Q,hD0] with x hx hdx
    have hh:=min_inverse_budget (P.q x) (D x) (P.M x) β (P.q_nonneg x) hdx (P.M_pos x) hβ
    dsimp [R,G,θ,E,D] at *
    rw [mul_comm ((∫ y,|P.f (x,y)-Q.f (x,y)| ∂ν)^(β/(1+β)))]
    linarith
  have hInt := integral_mono_ae hF.integral_prod_left (hR.add (hG.const_mul 2)) hpoint
  change (∫ x, (∫ y, |P.F (x,y) - Q.F (x,y)| ∂ν) ∂μ) ≤
    ∫ x, R x + 2 * G x ∂μ at hInt
  rw [← integral_prod _ hF, integral_add hR (hG.const_mul 2), integral_const_mul] at hInt
  have hgeom := LSV.integral_weighted_geometric_mean_le D E θ hθ hθ1 hD hE hD0 hE0
  have hEb := (P.inverse_budget β hβ hB).2
  have hEint0 : 0 ≤ ∫ x,E x ∂μ := integral_nonneg_of_ae hE0
  have hDb : 0 ≤ (∫ x,D x ∂μ)^θ := Real.rpow_nonneg (integral_nonneg_of_ae hD0) _
  have hpow := Real.rpow_le_rpow hEint0 hEb (sub_nonneg.mpr hθ1.le)
  have hlast := hgeom.trans (mul_le_mul_of_nonneg_left hpow hDb)
  have hfin := hInt.trans (add_le_add (le_refl (∫ x, R x ∂μ))
    (mul_le_mul_of_nonneg_left hlast (show 0 ≤ (2 : ℝ) by norm_num)))
  have hdi : (∫ x,D x ∂μ)=∫ z,|P.f z-Q.f z| ∂μ.prod ν := (integral_prod _ hd.abs).symm
  rw [hdi] at hfin
  simpa only [θ,exponent_complement β hβ,mul_assoc,mul_left_comm,mul_comm,R,G] using hfin

-- Marginal contraction with the actual p marginals.
theorem marginal_L1_le (P Q : DensityData μ ν) :
    (∫ x,|P.q x-Q.q x| ∂μ)≤∫ z,|P.p z-Q.p z| ∂μ.prod ν := by
  have hi : Integrable (fun z => |P.p z - Q.p z|) (μ.prod ν) :=
    (P.ip.sub Q.ip).abs
  rw [integral_prod _ hi]
  apply integral_mono_ae (P.q_integrable.sub Q.q_integrable).abs hi.integral_prod_left
  filter_upwards [P.ip.prod_right_ae,Q.ip.prod_right_ae] with x hp hq
  have hh := norm_integral_le_integral_norm (μ:=ν) (fun y=>P.p (x,y)-Q.p (x,y))
  rw [integral_sub hp hq] at hh
  change |P.q x - Q.q x| ≤ ∫ y, |P.p (x,y) - Q.p (x,y)| ∂ν
  simpa only [Real.norm_eq_abs, DensityData.q] using hh

-- Theorem 16.1c and Remark 16.2: retain actual masses, not unit normalization.
theorem mixed_flux_finite_mass (P Q : DensityData μ ν) :
    (∫ z,|Real.sqrt (P.F z*P.p z)-Real.sqrt (Q.F z*Q.p z)| ∂μ.prod ν) ≤
      Real.sqrt (∫ z,|P.F z-Q.F z| ∂μ.prod ν)*Real.sqrt (∫ z,P.p z ∂μ.prod ν)+
      Real.sqrt (∫ z,Q.p z ∂μ.prod ν)*Real.sqrt (∫ z,|P.p z-Q.p z| ∂μ.prod ν) := by
  have hh:=LSV.sqrt_product_L1_bound P.F P.p Q.F Q.p P.flux_data.1 P.ip Q.flux_data.1 Q.ip
    (ae_of_all _ P.F_nonneg) (ae_of_all _ P.p0) (ae_of_all _ Q.F_nonneg) (ae_of_all _ Q.p0)
  simp_rw [Real.sqrt_mul (P.F_nonneg _),Real.sqrt_mul (Q.F_nonneg _)]
  rw [Q.flux_data.2.2] at hh
  exact hh
end
end LSV.FluxEstimates
