/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.StabilityAssembly

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

namespace DensityData
variable (P : DensityData μ ν)
def regFlux (ε : ℝ) (z : X×Y) : ℝ := P.F z*(P.M z.1/(P.M z.1+ε))

theorem regFlux_measurable (ε : ℝ) : Measurable (P.regFlux ε) :=
  P.F_measurable.mul ((P.M_measurable.comp measurable_fst).div
    ((P.M_measurable.comp measurable_fst).add measurable_const))

theorem regFlux_between (ε : ℝ) (he : 0 < ε) (z : X×Y) :
    0≤P.regFlux ε z ∧ P.regFlux ε z≤P.F z := by
  have hm := P.M_pos z.1
  have hd : 0<P.M z.1+ε := by linarith
  refine ⟨mul_nonneg (P.F_nonneg z) (div_nonneg hm.le hd.le),?_⟩
  have hh : P.M z.1/(P.M z.1+ε)≤1 := (div_le_iff₀ hd).mpr (by linarith)
  simpa only [regFlux,mul_one] using mul_le_mul_of_nonneg_left hh (P.F_nonneg z)

theorem regFlux_integrable (ε : ℝ) (he : 0 < ε) : Integrable (P.regFlux ε) (μ.prod ν) := by
  apply P.flux_data.1.mono' (P.regFlux_measurable ε).aestronglyMeasurable
  exact ae_of_all _ (fun z=>by rw [Real.norm_of_nonneg (P.regFlux_between ε he z).1]; exact (P.regFlux_between ε he z).2)

theorem regFlux_quotient (ε : ℝ) (he : 0 < ε) :
    P.regFlux ε =ᵐ[μ.prod ν] (fun z=>P.f z/(P.M z.1+ε)) := by
  filter_upwards [P.F_quotient] with z hz
  have hm := P.M_pos z.1
  have hd : P.M z.1+ε≠0 := by positivity
  rw [regFlux,hz]
  field_simp [hm.ne',hd]

theorem regFlux_marginal (ε : ℝ) : ∀ᵐ x ∂μ,
    (∫ y,P.regFlux ε (x,y) ∂ν)=P.q x*(P.M x/(P.M x+ε)) := by
  filter_upwards [P.flux_data.2.1] with x hx
  simp only [regFlux,integral_mul_const,hx]

-- Exact defect before requesting any inverse moment.
theorem exact_reg_defect (ε : ℝ) (he : 0 < ε) :
    (∫ z,|P.F z-P.regFlux ε z| ∂μ.prod ν)=
      ∫ x,P.q x*(ε/(P.M x+ε)) ∂μ := by
  have hi : Integrable (fun z => |P.F z - P.regFlux ε z|) (μ.prod ν) :=
    (P.flux_data.1.sub (P.regFlux_integrable ε he)).abs
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [P.flux_data.1.prod_right_ae,(P.regFlux_integrable ε he).prod_right_ae,
    P.flux_data.2.1,P.regFlux_marginal ε] with x hf hr hq hm
  have hh : (fun y=>|P.F (x,y)-P.regFlux ε (x,y)|)=(fun y=>P.F (x,y)-P.regFlux ε (x,y)) := by
    funext y; exact abs_of_nonneg (sub_nonneg.mpr (P.regFlux_between ε he (x,y)).2)
  rw [hh,integral_sub hf hr,hq,hm]
  have hd : P.M x+ε ≠ 0 := by have h:=P.M_pos x; positivity
  field_simp [hd] <;> ring

theorem fractional_reg_defect (ε s : ℝ) (he : 0 < ε) (hs : 0 < s) (hs1 : s≤1)
    (hB : Integrable (P.inverseBudget s) (μ.prod ν)) :
    (∫ z,|P.F z-P.regFlux ε z| ∂μ.prod ν)≤ε^s*(∫ z,P.inverseBudget s z ∂μ.prod ν) := by
  let E := fun x=>P.q x*(P.M x)^(-s)
  have hi := (P.inverse_budget s hs hB).1
  have hD : Integrable (fun x=>P.q x*(ε/(P.M x+ε))) μ := by
    apply P.q_integrable.mono' (P.q_measurable.mul (measurable_const.div (P.M_measurable.add measurable_const))).aestronglyMeasurable
    refine ae_of_all _ (fun x=>?_)
    have hp := P.M_pos x
    have hd : 0<P.M x+ε := by linarith
    change ‖P.q x * (ε / (P.M x + ε))‖ ≤ P.q x
    rw [Real.norm_of_nonneg (mul_nonneg (P.q_nonneg x) (div_nonneg he.le hd.le))]
    have hratio : ε / (P.M x + ε) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (P.q_nonneg x)
  rw [P.exact_reg_defect ε he]
  have hh := integral_mono hD (hi.const_mul (ε^s)) (fun x=>by
    have hp:=P.M_pos x
    have hb := fractional_defect_bound (ε/P.M x) s (div_nonneg he.le hp.le) hs hs1
    calc
      _ = P.q x * ((ε / P.M x) / (1 + ε / P.M x)) := by
        rw [← defect_ratio (P.M x) ε hp he]
      _ ≤ P.q x * (ε / P.M x) ^ s := mul_le_mul_of_nonneg_left hb (P.q_nonneg x)
      _ = _ := by
        change _ = ε ^ s * (P.q x * P.M x ^ (-s))
        rw [Real.div_rpow he.le hp.le, Real.rpow_neg hp.le, div_eq_mul_inv]
        ring)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (P.inverse_budget s hs hB).2 (Real.rpow_nonneg he.le _))
-- Same density in both mixed fluxes: the second L1 term is identically zero.
theorem mixed_reg_defect (ε s : ℝ) (he : 0<ε) (hs : 0<s) (hs1 : s≤1)
    (hB : Integrable (P.inverseBudget s) (μ.prod ν)) :
    (∫ z,|Real.sqrt (P.F z*P.p z)-Real.sqrt (P.regFlux ε z*P.p z)| ∂μ.prod ν)≤
      Real.sqrt (ε^s*(∫ z,P.inverseBudget s z ∂μ.prod ν))*
      Real.sqrt (∫ z,P.p z ∂μ.prod ν) := by
  have h := LSV.sqrt_product_L1_bound P.F P.p (P.regFlux ε) P.p
    P.flux_data.1 P.ip (P.regFlux_integrable ε he) P.ip
    (ae_of_all _ P.F_nonneg) (ae_of_all _ P.p0)
    (ae_of_all _ (fun z=>(P.regFlux_between ε he z).1)) (ae_of_all _ P.p0)
  simp only [sub_self,abs_zero,integral_zero,Real.sqrt_zero,mul_zero,add_zero] at h
  have hb := Real.sqrt_le_sqrt (P.fractional_reg_defect ε s he hs hs1 hB)
  simp_rw [Real.sqrt_mul (P.F_nonneg _),Real.sqrt_mul ((P.regFlux_between ε he _).1)]
  exact h.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

end DensityData

-- Perturbed-density estimate, with inverse moment on the BASE density P.
theorem perturbed_regularised_flux (P Q : DensityData μ ν) (ε β s : ℝ)
    (he : 0<ε) (hβ : 0<β) (hs : 0<s) (hs1 : s≤1)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hS : Integrable (Q.inverseBudget s) (μ.prod ν))
    (hd : Integrable (fun z=>P.f z-Q.f z) (μ.prod ν)) :
    (∫ z,|P.F z-Q.regFlux ε z| ∂μ.prod ν)≤
      ε^s*(∫ z,Q.inverseBudget s z ∂μ.prod ν)+(∫ x,|P.q x-Q.q x| ∂μ)+
      2*(∫ z,P.inverseBudget β z ∂μ.prod ν)^(1/(1+β))*
        (∫ z,|P.f z-Q.f z| ∂μ.prod ν)^(β/(1+β)) := by
  have h1 : Integrable (fun z => |P.F z - Q.F z|) (μ.prod ν) :=
    (P.flux_data.1.sub Q.flux_data.1).abs
  have h2 : Integrable (fun z => |Q.F z - Q.regFlux ε z|) (μ.prod ν) :=
    (Q.flux_data.1.sub (Q.regFlux_integrable ε he)).abs
  have h3 : Integrable (fun z => |P.F z - Q.regFlux ε z|) (μ.prod ν) :=
    (P.flux_data.1.sub (Q.regFlux_integrable ε he)).abs
  have ht : (∫ z, |P.F z - Q.regFlux ε z| ∂μ.prod ν) ≤
      ∫ z, |P.F z - Q.F z| + |Q.F z - Q.regFlux ε z| ∂μ.prod ν :=
    integral_mono h3 (h1.add h2) fun z => by
      change |P.F z - Q.regFlux ε z| ≤ |P.F z - Q.F z| + |Q.F z - Q.regFlux ε z|
      rw [show P.F z - Q.regFlux ε z =
        (P.F z - Q.F z) + (Q.F z - Q.regFlux ε z) by ring]
      exact abs_add_le _ _
  rw [integral_add h1 h2] at ht
  linarith [quantitative_flux_stability P Q β hβ hB hd,Q.fractional_reg_defect ε s he hs hs1 hS]
end
end LSV.FluxEstimates
