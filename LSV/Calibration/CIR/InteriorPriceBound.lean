/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDates

/-!
# Uniform shifted kernel bounds from the canonical price density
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

theorem shifted (q : PriceDensity D.T ((D.target P).prices μ)) (ht : t ∈ Ioc 0 D.T)
    (hC : ∀ x, q.q (t,x) ≤ C/√t) (n : ℕ) (X : ℝ) :
    (∫ x, bump n (x-X) ∂priceKernel D P μ t) ≤ C/√t := by
  have hh := Window.kernel_reg n
  obtain ⟨B,hB⟩ := hh.bound
  have hm : Measurable (fun x => q.q (t,x)) :=
    q.measurable.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (fun x => bump n (x-X)) :=
    hh.1.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hg := (q.integrable t ht).mul_bdd he.aestronglyMeasurable
    (c := B) (ae_of_all _ fun _ => hB _)
  have hi := hh.1.continuous.integrable_of_hasCompactSupport hh.2 (μ := volume)
  change (∫ x, bump n (x-X) ∂((D.target P).prices μ t : Measure ℝ)) ≤ _
  rw [← q.law t ht,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (q.positive t ht x).le,smul_eq_mul]
  refine (integral_mono hg ((hi.comp_sub_right X).const_mul (C/√t))
    (fun x => mul_le_mul_of_nonneg_right (hC x) (entropyScalarKernel_nonnegative _ _))).trans ?_
  rw [integral_const_mul,integral_sub_right_eq_self,
    show (∫ x, bump n x) = 1 from (entropyScalarBump n).integral_normed,mul_one]

theorem factor_dom {z : Cell} (hp : (L.dynamics hi).good (t,z)) :
    (L.dynamics hi).r (t,z) ≤ L.factor hi t z := by
  have hr : 0 ≤ L.ratio hi t z := div_nonneg hp.2.1.le hp.2.2
  have he : (L.dynamics hi).a (t,z) = D.a (t,z.1) * L.ratio hi t z := by
    simp only [Dynamics.a,InteriorDensity.variance,ratio,dynamics,mul_div_assoc]
  refine ((L.dynamics hi).r_bound hp).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (mul_nonneg zero_le_two hp.1.1.le))
  rw [he]
  exact mul_le_mul_of_nonneg_right (D.H.bounds t (Ioc_subset_Icc_self hp.1) z.1).2 hr

theorem horizon_price (D : Market) (ht : t ∈ Ioc 0 D.T) (hc : 0 ≤ C) :
    2*t*(1+D.H.hi)*(C/√t) ≤ 2*√D.T*(1+D.H.hi)*C := by
  have hb := D.H.bounds t (Ioc_subset_Icc_self ht) 0
  have hd := D.H.positive.trans_le (hb.1.trans hb.2)
  have hs := sqrt_pos_of_pos ht.1
  calc
    _ = 2*√t*(1+D.H.hi)*C := by field_simp; rw [sq_sqrt ht.1.le,mul_comm t C]
    _ ≤ _ := by gcongr; exact ht.2


end Young

end FirstMoment

end
end LSV.Calibration.CIR
