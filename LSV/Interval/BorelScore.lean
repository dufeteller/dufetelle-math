/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScoreRepresentation

/-!
# A single Borel version of the scalar score

The limsup of a fixed sequence of difference quotients agrees with the
derivative at every differentiability point. No joint continuity of the
price density in time and price is used.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

namespace PriceDensity
variable {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q)

private def step (n : ℕ) := 1 / ((n : ℝ) + 1)

def slope (w : ℝ × ℝ) :=
  limsup (fun n => (step n)⁻¹ * (q.q (w.1,w.2+step n) - q.q w)) atTop

def score (w : ℝ × ℝ) := q.slope w / q.q w

theorem slope_measurable : Measurable q.slope := by
  exact Measurable.limsup (fun n => measurable_const.mul
    ((q.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const (step n)))).sub q.measurable))

theorem score_measurable : Measurable q.score := q.slope_measurable.div q.measurable

theorem slope_eq {t x D : ℝ} (hd : HasDerivAt (fun y => q.q (t,y)) D x) :
    q.slope (t,x) = D := by
  have hh : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => by
      change 0 < 1 / ((n : ℝ)+1)
      positivity⟩
  exact (hd.tendsto_slope_zero_right.comp hh).limsup_eq

theorem score_of_bound {r s E t : ℝ} (ht : t ∈ Ioc 0 T)
    (h : ScoreBound (Q t) r s E) (hrs : r.HolderConjugate s) (hE : 0 ≤ E) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun x => q.q (t,x)) a b) ∧
    (∀ᵐ x ∂volume, HasDerivAt (fun y => q.q (t,y)) (q.q (t,x) * q.score (t,x)) x) ∧
    Integrable (fun x => |q.score (t,x)|^r) (Q t : Measure ℝ) ∧
      (∫ x, |q.score (t,x)|^r ∂(Q t : Measure ℝ)) ≤ E := by
  obtain ⟨S,hi,hb,hac,hd⟩ := h.density_derivative q ht hrs hE
  have he : S =ᵐ[volume] fun x => q.score (t,x) := by
    filter_upwards [hd] with x hx
    simp only [score,q.slope_eq hx,mul_div_cancel_left₀ _ (q.positive t ht x).ne']
  have hu : (fun x => |S x|^r) =ᵐ[(Q t : Measure ℝ)] fun x => |q.score (t,x)|^r := by
    rw [← q.law t ht]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (he.mono fun _ hx => congrArg (fun y : ℝ => |y|^r) hx)
  refine ⟨hac,?_,hi.congr hu,(integral_congr_ae hu).symm.trans_le hb⟩
  filter_upwards [hd,he] with x hx hx'
  rw [← hx']
  exact hx

end PriceDensity
end
end LSV.Interval
