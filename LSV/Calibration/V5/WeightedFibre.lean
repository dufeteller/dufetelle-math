/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Grade

/-!
# Integrability and vanishing trace for the finite Gibbs law
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {z : Inputs d ι} {f g : ℝ → ℝ} {j : ℕ}


def density (z : Inputs d ι) := (A.atTime z.1).u z.2.1 z.2.2

theorem density_pos (z : Inputs d ι) (y : ℝ) : 0 < A.density z y :=
  (A.atTime z.1).u_pos _ _ _

theorem law_average (z : Inputs d ι) (f : ℝ → ℝ) :
    (∫ y, f y ∂A.law z) = ∫ y in d.I, A.density z y * f y :=
  integral_tilted _ _

theorem law_ac (z : Inputs d ι) : A.law z ≪ volume.restrict d.I :=
  tilted_absolutelyContinuous _ _

theorem density_mul (hi : Integrable f (A.law z)) :
    IntegrableOn (fun y => A.density z y * f y) d.I := by
  let F := A.atTime z.1
  have he := (integrable_tilted_iff (F.integrable_exp z.2.1 z.2.2) _).mp hi
  refine (he.div_const (F.partition z.2.1 z.2.2)).congr (ae_of_all _ fun y => ?_)
  simp only [density,u,smul_eq_mul,div_mul_eq_mul_div,F]

include hL
theorem grade_bound (hf : Grade P z.1 j f) (hj : j ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂volume.restrict d.I,
      ‖exp ((A.atTime z.1).exponent z.2.1 z.2.2 y) * f y‖ ≤ C * exp (-P.rate * P.U (z.1,y)) := by
  let F := A.atTime z.1
  let θ := z.2.1
  let x := z.2.2
  obtain ⟨K,hK,k⟩ := hf.bound
  have hs := sq_pos_of_pos F.ht.1
  have hα := P.alpha_pos
  have hr := P.rate_pos
  have he : (P.rate + (j:ℝ)*P.alpha) * F.t^2 ≤ F.L := by
    refine le_trans (mul_le_mul ?_ (pow_le_pow_left₀ F.ht.1.le F.ht.2 2)
      (sq_nonneg _) (by positivity : 0 ≤ P.rate+4*P.alpha)) hL
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le) _
  refine ⟨K * F.cap θ,mul_nonneg hK (exp_pos _).le,?_⟩
  filter_upwards [k,ae_restrict_mem d.isOpen.measurableSet] with y hy hi
  have hb : (∑ i, θ i * F.test i (x,y)) ≤ ∑ i, |θ i| * ‖F.test i‖ := by
    refine Finset.sum_le_sum (fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((F.test i).norm_coe_le_norm _) (abs_nonneg _)
  have hu := zero_le_one.trans (P.lower _ (Ioc_subset_Icc_self F.ht) y hi)
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc K,← exp_add,cap,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  change exp (F.exponent θ x y + j * P.alpha * P.U (F.t,y)) ≤
    exp ((∑ i, |θ i| * ‖F.test i‖) / F.t^2 + -P.rate * P.U (F.t,y))
  rw [exp_le_exp,exponent]
  apply le_of_mul_le_mul_right _ hs
  rw [add_mul,add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
  linarith only [hb,mul_le_mul_of_nonneg_right he hu]

theorem integrable_grade (hf : Grade P z.1 j f) (hj : j ≤ 4) : Integrable f (A.law z) := by
  obtain ⟨C,hC,h⟩ := A.grade_bound hL (z := z) hf hj
  let F := A.atTime z.1
  have hm := (F.measurable_exp z.2.1).comp (measurable_const (a := z.2.2) |>.prodMk measurable_id)
  apply (integrable_tilted_iff (F.integrable_exp z.2.1 z.2.2) _).mpr
  refine (P.integrable.const_mul C).mono' (hm.mul hf.measurable).aestronglyMeasurable ?_
  filter_upwards [h,ae_restrict_mem d.isOpen.measurableSet] with y hy hi
  exact hy.trans (mul_le_mul_of_nonneg_left (P.majorant _
    (Ioc_subset_Icc_self z.1.property) y hi) hC)

theorem decays (hf : Grade P z.1 j f) (hj : j ≤ 4) :
    P.Decays z.1 (fun y => A.density z y * f y) := by
  obtain ⟨C,_,h⟩ := A.grade_bound hL (z := z) hf hj
  let F := A.atTime z.1
  have hp := F.partition_pos z.2.1 z.2.2
  refine ⟨P.rate,P.rate_pos,C / F.partition z.2.1 z.2.2,?_⟩
  filter_upwards [h] with y hy
  rw [density,u,div_mul_eq_mul_div,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hy hp.le

theorem parts {v v' : ℝ → ℝ} {k : ℕ}
    (hu : SectionDerivative d.I (A.density z) (fun y => A.density z y * g y))
    (hg : Grade P z.1 1 g) (hv : Grade P z.1 j v) (hv' : Grade P z.1 k v')
    (hj : j ≤ 3) (hk : k ≤ 4) (hd : SectionDerivative d.I v v') :
    (∫ y, v' y ∂A.law z) = -(∫ y, g y * v y ∂A.law z) := by
  have he : SectionDerivative d.I (fun y => A.density z y * v y)
      (fun y => A.density z y * (g y * v y + v' y)) := by
    simp only [mul_add,← mul_assoc]
    exact hu.mul hd
  have hi := A.integrable_grade hL (z := z) (hg.mul hv) (by omega)
  have hl := A.integrable_grade hL (z := z) hv' hk
  have hz := ((A.decays hL (z := z) hv (by omega)).integral_derivative
    (Ioc_subset_Icc_self z.1.property) he (A.density_mul (hi.add hl))).1
  have hh : (∫ y, g y * v y + v' y ∂A.law z) = 0 := (A.law_average _ _).trans hz
  rw [integral_add hi hl] at hh
  linarith

omit hL in
theorem grade_log (z : Inputs d ι) : Grade P z.1 1 (fun y => log (A.density z y)) := by
  let F := A.atTime z.1
  let θ := z.2.1
  let x := z.2.2
  have ht := Ioc_subset_Icc_self z.1.property
  have h : Grade P z.1 0 (fun y => ∑ i, θ i * F.test i (x,y)) := by
    have hc (i : ι) := (F.test i).continuous
    refine Grade.bounded (by fun_prop) (K := ∑ i, |θ i| * ‖F.test i‖)
      (by positivity) (fun y => (norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul,Real.norm_eq_abs (θ i)]
    exact mul_le_mul_of_nonneg_left ((F.test i).norm_coe_le_norm _) (abs_nonneg _)
  have he : (fun y => log (A.density z y)) =
      fun y => F.exponent θ x y - log (F.partition θ x) := by
    funext y
    rw [density,u,log_div (exp_pos _).ne' (F.partition_pos θ x).ne',log_exp]
  rw [he]
  exact (((h.mono ht (Nat.zero_le 1)).sub
    ((Grade.fields P ht).2.1.const_mul F.L)).div_const (F.t^2)).sub
      ((Grade.const _).mono ht (Nat.zero_le 1))

theorem entropy_upper (hu : SectionDerivative d.I (A.density z)
    (fun y => A.density z y * g y)) (hg : Grade P z.1 1 g) :
    (∫ y, log (A.density z y) ∂A.law z) ≤ ∫ y, |g y| ∂A.law z := by
  have hd : P.Decays z.1 (A.density z) := by
    simpa only [mul_one] using A.decays hL (z := z) (Grade.const 1) (by decide)
  have hb := (hd.integral_derivative (Ioc_subset_Icc_self z.1.property) hu
    (A.density_mul (A.integrable_grade hL (z := z) hg (by decide)))).2
  have hh : ∀ᵐ y ∂A.law z, log (A.density z y) ≤ ∫ w, |g w| ∂A.law z := by
    filter_upwards [(A.law_ac z).ae_le hb] with y hy
    rw [A.law_average]
    simp only [abs_mul,abs_of_pos (A.density_pos _ _)] at hy
    linarith [Real.log_le_sub_one_of_pos (A.density_pos z y)]
  have he := integral_mono_ae (A.integrable_grade hL (z := z) (A.grade_log z) (by decide))
    (integrable_const _) hh
  rwa [integral_const,probReal_univ,one_smul] at he

end Stage
end
end LSV.Calibration.V5
