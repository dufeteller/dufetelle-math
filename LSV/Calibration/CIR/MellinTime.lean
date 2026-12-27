/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MellinBound
import LSV.Calibration.CIR.DynamicBall

/-!
# Uniform inverse moments including initial mass at the origin
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


open Transition (small large)

def mellinCost (P : Parameters) (T p : ℝ) (m : ℕ) :=
  (T^m*|small p| + (P.σ^2*P.d T/2)^(-P.ν)*T^((m:ℝ)-P.ν)*|large P.ν p|)/Gamma p

theorem inverse_time {t : ℝ} (ht : t ∈ Ioc 0 D.T) (hp : 0 < p) (hp' : p < P.ν)
    (hm : P.ν ≤ m) :
    Integrable (fun z => z.2^(-p)) (U.h.ν t : Measure (ℝ × ℝ)) ∧
    t^m*(∫ z, z.2^(-p) ∂(U.h.ν t : Measure (ℝ × ℝ))) ≤ mellinCost P D.T p m := by
  have H := U.solution.factor_transition U.core ht
  have hg : Measurable (fun y : ℝ => y^(-p)) := by fun_prop
  have hi := (H.inverse_moment hp.le).mpr hp'
  have hb := H.mellin_upper hp hp'
  rw [integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable] at hi
  rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable] at hb
  refine ⟨hi,?_⟩
  let a := P.σ^2*P.d D.T/2
  have ha : 0 < a := div_pos (mul_pos (sq_pos_of_pos P.hs) (exp_pos _)) two_pos
  have ht' := ht.1
  have hs : t^m*(P.c t)^(-P.ν) ≤ a^(-P.ν)*D.T^((m:ℝ)-P.ν) := by
    refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (mul_pos ha ht')
      (show a*t ≤ P.c t from P.c_lower ht.1.le ht.2) (neg_nonpos.mpr P.positive.le))
      (pow_nonneg ht'.le m)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow ht'.le ht.2 (sub_nonneg.mpr hm)) (rpow_nonneg ha.le _))
    rw [mul_rpow ha.le ht'.le,sub_eq_add_neg,rpow_add ht',rpow_natCast]
    exact le_of_eq (by ring)
  rw [mellinCost,le_div_iff₀ (Gamma_pos_of_pos hp),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg ht'.le _)).trans ?_
  rw [mul_add,← mul_assoc]
  have hc := H.scale
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg ht'.le _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le ht.2 _) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
theorem inverse_cylinder (hp : 0 < p) (hp' : p < P.ν) (hm : P.ν ≤ m) :
    Budget (D.model P).cylinder (fun z => z.1.1^m * (z.2^(-p)*U.h.p z))
      (D.T*mellinCost P D.T p m) := by
  let B := mellinCost P D.T p m
  let f (z : Cylinder) := |z.1.1|^m * |z.2^(-p)| * U.h.p z
  have he : (∫ _ : ℝ, B ∂(D.model P).clock) = D.T*B := by
    change (∫ _ in Icc (0:ℝ) D.T, B) = _
    rw [setIntegral_const,Real.volume_real_Icc_of_le D.pos.le,sub_zero,smul_eq_mul]
  have hv : f =ᵐ[(D.model P).cylinder] fun z => z.1.1^m * (z.2^(-p)*U.h.p z) := by
    filter_upwards [(D.model P).ae_domain] with z hz
    unfold f
    rw [abs_of_nonneg (show 0 ≤ z.1.1 from hz.1.1),abs_of_nonneg (rpow_nonneg (show 0 ≤ z.2 from hz.2.le) _),mul_assoc]
  have hu : Integrable f (D.model P).cylinder ∧
      (∫ z, f z ∂(D.model P).cylinder) ≤ D.T*B := by
    rw [← he]
    refine Model.spatial_mass_bound (d := D.model P)
      (show Measurable f from Measurable.mul (by fun_prop) U.h.measurable)
      (fun z => mul_nonneg (by positivity) (U.h.nonnegative z)) (integrable_const B) ?_
    filter_upwards [U.h.slices,(D.model P).ae_clock] with t hl ht
    obtain ⟨hi,hh⟩ := U.inverse_time ht hp hp' hm
    have hg := Model.slice_measurable U.h.measurable t
    have hn (z) : 0 ≤ Model.slice U.h.p t z := U.h.nonnegative _
    have ha : (fun z : ℝ × ℝ => z.2^(-p)) =ᵐ[(U.h.ν t : Measure (ℝ × ℝ))]
        fun z => |z.2^(-p)| := by
      filter_upwards [U.h.lives t] with z hz
      exact (abs_of_nonneg (rpow_nonneg hz _)).symm
    rw [integral_congr_ae ha,← integral_const_mul] at hh
    have hj := (hi.congr ha).const_mul (t^m)
    rw [hl,Model.sliceLaw,integrable_withDensity_iff_integrable_smul₀'
      hg.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hj
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hj
    rw [hl,Model.sliceLaw,integral_withDensity_ofReal _ _ hg.aemeasurable (ae_of_all _ hn)] at hh
    have hf : Model.slice f t = fun z => Model.slice U.h.p t z * (t^m * |z.2^(-p)|) := by
      funext z
      simp only [Model.slice,f,abs_of_pos ht.1]
      ring
    rw [Model.spatialMass,hf]
    exact ⟨hj,hh⟩
  exact ⟨hu.1.congr hv,(integral_congr_ae hv.symm).le.trans hu.2⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
