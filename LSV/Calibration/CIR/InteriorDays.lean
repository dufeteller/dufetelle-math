/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorPriceBound

/-!
# One full set of dates controls all price centers and smoothing scales
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)

open V5.Tests (value)
open Compensation (times)
open scoped ContDiff

open InteriorDensity (Dynamics Window avg)
variable {R : ℝ} (W : Window P R)


open InteriorDensity (bump)
open LSV.Interval (PriceDensity)

theorem days (q : PriceDensity D.T ((D.target P).prices μ)) :
    ∃ K : ℝ, ∀ᵐ t ∂times D.T, Window.Day (L.dynamics hi) L.dateKernel K t := by
  obtain ⟨C,hc,hC⟩ := q.bound
  let J := L.dynamics hi
  refine ⟨max (1+2*D.T*(1+D.H.hi)) (2*√D.T*(1+D.H.hi)*C),?_⟩
  filter_upwards [L.factor_dates hi,L.good_dates hi,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 D.T) measurableSet_Ioc]
    with t hf hg ht
  have hb := D.H.bounds t (Ioc_subset_Icc_self ht) 0
  have hd := D.H.positive.trans_le (hb.1.trans hb.2)
  have he : ∀ᵐ b ∂L.dateKernel t, J.r (t,b) ≤ L.factor hi t b :=
    hg.mono fun _ hp => L.factor_dom hi hp
  have hr : Integrable (fun b => J.r (t,b)) (L.dateKernel t) := by
    refine hf.1.mono' (J.meas_r.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [he] with b hh
    rwa [Real.norm_eq_abs,abs_of_nonneg (J.rp _)]
  refine ⟨hg,(integrable_const 1).fun_add hr,?_,fun n X => ?_⟩
  · have hm := hf.2 (fun _ => 1) (hf.1.mul_const 1)
    simp only [mul_one,integral_const,probReal_univ,one_smul] at hm
    refine le_trans ?_ (le_max_left _ _)
    change (∫ b, 1 + J.r (t,b) ∂L.dateKernel t) ≤ _
    rw [integral_add (integrable_const _) hr,integral_const,probReal_univ,one_smul]
    refine add_le_add le_rfl ((integral_mono_ae hr hf.1 he).trans ?_)
    rw [hm]
    gcongr
    exact ht.2
  obtain ⟨B,hB⟩ := (Window.kernel_reg n).bound
  have hm : Measurable (fun b : Cell => bump n (b.1-X)) :=
    (Window.kernel_reg n).1.continuous.measurable.comp (measurable_fst.sub measurable_const)
  have ha : ∀ᵐ b ∂L.dateKernel t, ‖bump n (b.1-X)‖ ≤ B := ae_of_all _ fun b => hB _
  have hf' := hf.1.mul_bdd hm.aestronglyMeasurable ha
  have hr' := hr.mul_bdd hm.aestronglyMeasurable ha
  refine le_trans ?_ (le_max_right _ _)
  refine (integral_mono_ae hr' hf' (he.mono fun _ hh =>
    mul_le_mul_of_nonneg_right hh (entropyScalarKernel_nonnegative _ _))).trans ?_
  rw [hf.2 (fun x => bump n (x-X)) hf']
  exact (mul_le_mul_of_nonneg_left (shifted q ht (hC t ht) n X)
    (mul_nonneg (mul_nonneg zero_le_two ht.1.le) (by positivity))).trans
      (horizon_price D ht hc.le)


end Young

end FirstMoment

end
end LSV.Calibration.CIR
