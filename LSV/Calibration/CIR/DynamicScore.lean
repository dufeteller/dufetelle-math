/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicFields

/-!
# Weighted price moments at any real order for the physical constructions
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


def mass (T : ℝ) (m : ℕ) := T^m*T

theorem one_budget : Budget U.law (fun _ => 1) (mass D.T m) := by
  let f (z : ℝ × ℝ) := z.1^U.F.m*(1:ℝ)
  have he : (∫ _ in Ioc (0:ℝ) D.T, D.T^m) = mass D.T m := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le D.pos.le,sub_zero,smul_eq_mul,mul_comm]
    rfl
  have hh := U.F.price_bound (g := f) (by unfold f;fun_prop) (integrable_const (D.T^m)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ⟨fun _ => mul_nonneg (pow_nonneg ht.1.le _) zero_le_one,
      integrable_const (t^U.F.m*1),?_⟩
    simp only [f,integral_const,probReal_univ,one_smul,mul_one,U.power]
    exact pow_le_pow_left₀ ht.1.le ht.2 _)
  rw [law]
  exact ⟨(U.F.paid_transfer _).1.mpr hh.1,(U.F.paid_transfer _).2.le.trans (hh.2.trans_eq he)⟩

theorem scalar_moment (hm : p/2 ≤ m) (hk : 0 ≤ K)
    (hu : V5.ScoreBands D.T p K (V5.scorePower U.F.q p))
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      Integrable (fun x => |U.F.q.score (t,x)|^p) (U.F.Z.Q t : Measure ℝ)) :
    Budget U.law (fun z => |U.F.q.score z|^p) (LogApprox.fee D.T m p K*D.T) := by
  have ht := LogApprox.dyadic_fee hu D.pos hk (by positivity) hm
  let f (z : ℝ × ℝ) := z.1^U.F.m * |U.F.q.score z|^p
  have mg : Measurable f :=
    (measurable_fst.pow_const U.F.m).mul ((continuous_abs.measurable.comp U.F.q.score_measurable).pow_const _)
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at hf
  have hh := U.F.price_bound mg ht.integrable (by
    filter_upwards [hf,ae_restrict_mem measurableSet_Ioc] with t h ht
    refine ⟨fun _ => mul_nonneg (pow_nonneg ht.1.le _) (rpow_nonneg (abs_nonneg _) _),
      h.const_mul (t^U.F.m),?_⟩
    dsimp only [f]
    rw [integral_const_mul,U.power,Real.rpow_natCast]
    exact le_rfl)
  exact ⟨(U.F.paid_transfer _).1.mpr hh.1,
    (U.F.paid_transfer _).2.le.trans (hh.2.trans ht.upper)⟩

theorem growth : ∀ᵐ z ∂U.law, |U.J z| ≤ Score.constant (D.target P) * (1+|U.F.q.score z|) := by
  apply U.F.paid_ac.ae_le
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_le (Score.measurable (d := D.data P) U.F.q).norm
      (measurable_const.mul (measurable_const.add U.F.q.score_measurable.norm))
  filter_upwards [show ∀ᵐ t ∂Fisher.times D.T, t ∈ Ioc 0 D.T from
    ae_restrict_mem measurableSet_Ioc] with t ht
  exact Score.growth (D.target P) U.F.q ht

end Quadratic.Construction
end
end LSV.Calibration.CIR
