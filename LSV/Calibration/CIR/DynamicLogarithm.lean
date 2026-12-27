/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicQuotient

/-!
# Regularization of a bounded logarithm on absolutely continuous sections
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


variable {f g : ℝ → ℝ} {δ : ℝ}

theorem log_line (hf : SectionDerivative univ f g) (he : ∀ᵐ x, f x ∈ Icc 0 1)
    (hd : 0 < δ) :
    SectionDerivative univ (fun x => log (δ+f x)) (fun x => g x/(δ+f x)) := by
  obtain ⟨u,hu,hc,ha,hb⟩ := hf.line
  have hh : (fun x => min 1 (max 0 (u x))) = u := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (continuous_const.min (continuous_const.max hc)) hc
    filter_upwards [hu,he] with x hx hx'
    rw [hx,max_eq_right hx'.1,min_eq_right hx'.2]
  have hi (x : ℝ) : u x ∈ Icc 0 1 := by
    rw [← congrFun hh x]
    exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  have hs : ContDiffOn ℝ 1 (fun s => log (δ+s)) (Icc 0 1) :=
    (contDiffOn_const.add contDiffOn_id).log fun _ hx => (add_pos_of_pos_of_nonneg hd hx.1).ne'
  obtain ⟨K,hK⟩ := hs.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨fun x => log (δ+u x),hu.mono (fun x hx => by simp only [hx]),
    fun a b => hK.comp_absolutelyContinuousOnInterval (fun x _ => hi x) (ha a b),?_⟩
  filter_upwards [hu,hb] with x hx hx'
  rw [← hx]
  exact (hx'.const_add δ).log (add_pos_of_pos_of_nonneg hd (hi x).1).ne'

theorem log_inverse (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    MemLp (fun z => log (U.ℒ z)) 2 U.law := by
  refine (memLp_two_iff_integrable_sq U.ℒ_meas.log.aestronglyMeasurable).mpr ?_
  refine ((U.one_budget.integrable.fun_add h.integrable).const_mul 4).mono'
    (U.ℒ_meas.log.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [U.ae_fibres] with z hz
  obtain ⟨hl,hu⟩ := U.ℒ_bounds hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (log_square hl).trans (mul_le_mul_of_nonneg_left (add_le_add hu ?_) (by norm_num))
  rw [← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_ge hl hu (neg_le_neg hp)

end Quadratic.Construction
end
end LSV.Calibration.CIR
