/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.SectionalMass
import LSV.Calibration.FluxEstimates.InverseJensen

open MeasureTheory Set Filter
open scoped ENNReal
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

-- Primitive inputs only. The field `section` is the book's fibre finiteness,
-- not global integrability of vp or a postulated calibration identity.
structure DensityData (μ : Measure X) (ν : Measure Y) where
  p : X × Y → ℝ
  v : X × Y → ℝ
  mp : Measurable p
  mv : Measurable v
  ip : Integrable p (μ.prod ν)
  p0 : ∀ z, 0 ≤ p z
  vpos : ∀ z, 0 < v z
  section_integrable : ∀ᵐ x ∂μ, 0 < (∫ y,p (x,y) ∂ν) →
    Integrable (fun y=>v (x,y)*p (x,y)) ν

namespace DensityData
variable (P : DensityData μ ν)
def f (z : X × Y) : ℝ := P.v z * P.p z
def q (x : X) : ℝ := ∫ y, P.p (x,y) ∂ν
def A (x : X) : ℝ := ∫ y, P.f (x,y) ∂ν
def M (x : X) : ℝ := if 0 < P.q x ∧ 0 < P.A x then P.A x/P.q x else 1
def F (z : X × Y) : ℝ := sectionFlux P.q P.A P.f z
def inverseBudget (β : ℝ) (z : X × Y) : ℝ := (P.v z)^(-β)*P.p z

theorem f_measurable : Measurable P.f := P.mv.mul P.mp
theorem q_measurable : Measurable P.q := P.mp.stronglyMeasurable.integral_prod_right'.measurable
theorem A_measurable : Measurable P.A := P.f_measurable.stronglyMeasurable.integral_prod_right'.measurable
theorem q_integrable : Integrable P.q μ := P.ip.integral_prod_left
theorem q_nonneg (x : X) : 0 ≤ P.q x := integral_nonneg (fun y=>P.p0 (x,y))
theorem f_nonneg (z : X × Y) : 0 ≤ P.f z := mul_nonneg (P.vpos z).le (P.p0 z)
theorem M_pos (x : X) : 0 < P.M x := by
  unfold M; split_ifs with h
  · exact div_pos h.2 h.1
  · norm_num

theorem M_measurable : Measurable P.M := by
  unfold M
  exact (P.A_measurable.div P.q_measurable).ite
    ((measurableSet_lt measurable_const P.q_measurable).inter
      (measurableSet_lt measurable_const P.A_measurable)) measurable_const

theorem F_measurable : Measurable P.F := by
  unfold F sectionFlux
  exact ((P.q_measurable.comp measurable_fst).mul
    (P.f_measurable.div (P.A_measurable.comp measurable_fst))).ite
    ((measurableSet_lt measurable_const (P.q_measurable.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (P.A_measurable.comp measurable_fst))) measurable_const

-- At a zero marginal the original density, and hence its numerator, vanish a.e.
theorem zero_fibre (x : X) (hp : Integrable (fun y=>P.p (x,y)) ν)
    (hq : P.q x = 0) : (fun y=>P.f (x,y)) =ᵐ[ν] 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν (fun y=>P.p0 (x,y))) hp).mp hq
  filter_upwards [hz] with y hy
  simp [f,hy]

theorem fibre_data : ∀ᵐ x ∂μ, Integrable (fun y=>P.f (x,y)) ν ∧
    (0 < P.q x → 0 < P.A x) := by
  filter_upwards [P.ip.prod_right_ae,P.section_integrable] with x hp hs
  by_cases hq : 0 < P.q x
  · have hi := hs hq
    refine ⟨hi,fun _=>?_⟩
    have hAn : 0 ≤ P.A x := integral_nonneg (fun y=>P.f_nonneg (x,y))
    by_contra h
    have hz : P.A x = 0 := le_antisymm (le_of_not_gt h) hAn
    have hfz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all ν (fun y=>P.f_nonneg (x,y))) hi).mp hz
    have hpz : (fun y=>P.p (x,y)) =ᵐ[ν] 0 := by
      filter_upwards [hfz] with y hy
      change P.v (x,y)*P.p (x,y)=0 at hy
      exact (mul_eq_zero.mp hy).resolve_left (P.vpos (x,y)).ne'
    have he : P.q x = 0 := by
      change (∫ y,P.p (x,y) ∂ν)=0
      rw [integral_congr_ae hpz]
      simp
    linarith
  · have hz := P.zero_fibre x hp (le_antisymm (le_of_not_gt hq) (P.q_nonneg x))
    exact ⟨(integrable_zero _ _ _).congr hz.symm,fun h=>False.elim (hq h)⟩

theorem flux_data : Integrable P.F (μ.prod ν) ∧
    (∀ᵐ x ∂μ, (∫ y,P.F (x,y) ∂ν)=P.q x) ∧
    (∫ z,P.F z ∂μ.prod ν)=∫ z,P.p z ∂μ.prod ν := by
  have hf : ∀ᵐ x ∂μ, 0 < P.q x → Integrable (fun y => P.f (x,y)) ν ∧
      0 < P.A x ∧ (∫ y, P.f (x,y) ∂ν) = P.A x :=
    P.fibre_data.mono (fun x hx hq => ⟨hx.1, hx.2 hq, rfl⟩)
  have hh := sectional_flux_integrable μ ν P.q P.A P.f P.q_integrable
    (ae_of_all μ P.q_nonneg) P.F_measurable.aestronglyMeasurable
    (ae_of_all _ P.f_nonneg) hf
  exact ⟨hh.1, hh.2.1, hh.2.2.trans (integral_prod P.p P.ip).symm⟩

theorem F_nonneg (z : X × Y) : 0 ≤ P.F z := by
  unfold F sectionFlux
  split_ifs with h
  · exact mul_nonneg h.1.le (div_nonneg (P.f_nonneg z) h.2.le)
  · exact le_rfl

theorem F_quotient : P.F =ᵐ[μ.prod ν] (fun z=>P.f z/P.M z.1) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun P.F_measurable
    (P.f_measurable.div (P.M_measurable.comp measurable_fst)))).mpr
  filter_upwards [P.ip.prod_right_ae,P.fibre_data] with x hp hf
  by_cases hq : 0 < P.q x
  · have hA := hf.2 hq
    exact ae_of_all _ (fun y=>by
      change P.F (x,y) = P.f (x,y) / P.M x
      simp only [F, sectionFlux, M, hq, hA, and_self, ite_true]
      field_simp [hq.ne', hA.ne'])
  · filter_upwards [P.zero_fibre x hp (le_antisymm (le_of_not_gt hq) (P.q_nonneg x))] with y hy
    simp [F,sectionFlux,M,hq,hy]

-- Integrated inverse Jensen derived from fibre moments. No first inverse
-- moment and no uniform bound on M is required.
theorem inverse_budget (β : ℝ) (hβ : 0 < β)
    (hi : Integrable (P.inverseBudget β) (μ.prod ν)) :
    Integrable (fun x=>P.q x*(P.M x)^(-β)) μ ∧
    (∫ x,P.q x*(P.M x)^(-β) ∂μ) ≤ ∫ z,P.inverseBudget β z ∂μ.prod ν := by
  have hf : ∀ᵐ x ∂μ, P.q x*(P.M x)^(-β) ≤ ∫ y,P.inverseBudget β (x,y) ∂ν := by
    filter_upwards [P.ip.prod_right_ae,P.fibre_data,hi.prod_right_ae] with x hp hfx hx
    by_cases hq : 0 < P.q x
    · have hA := hfx.2 hq
      rw [M, if_pos ⟨hq,hA⟩]
      exact conditional_inverse_rpow_all ν (fun y=>P.p (x,y)) (fun y=>P.v (x,y))
          (P.q x) β hq hβ hp (ae_of_all _ (fun y=>P.p0 (x,y))) rfl
          (fun y=>P.vpos (x,y)) hfx.1 hx
    · have hqz := le_antisymm (le_of_not_gt hq) (P.q_nonneg x)
      rw [hqz,zero_mul]
      exact integral_nonneg (fun y=>mul_nonneg (Real.rpow_nonneg (P.vpos (x,y)).le _) (P.p0 (x,y)))
  have hm : Measurable (fun x=>P.q x*(P.M x)^(-β)) :=
    P.q_measurable.mul (P.M_measurable.pow_const _)
  have h0 : ∀ x, 0 ≤ P.q x*(P.M x)^(-β) := fun x=>mul_nonneg (P.q_nonneg x) (Real.rpow_nonneg (P.M_pos x).le _)
  have hI : Integrable (fun x=>P.q x*(P.M x)^(-β)) μ := by
    apply hi.integral_prod_left.mono' hm.aestronglyMeasurable
    filter_upwards [hf] with x hx
    simpa only [Real.norm_of_nonneg (h0 x)] using hx
  exact ⟨hI,(integral_mono_ae hI hi.integral_prod_left hf).trans_eq (integral_prod _ hi).symm⟩
end DensityData
end
end LSV.FluxEstimates
