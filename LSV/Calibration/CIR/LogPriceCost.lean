/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogWeight

/-!
# The weighted price budget from a dyadic bound on the scalar score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {T m j s : ℝ}

open LSV.Interval (PriceDensity)
open ProbabilityTheory
variable {ν : ℝ → ProbabilityMeasure ℝ} (p : PriceDensity T ν) {G : ℝ × ℝ → ℝ}


def charge (N : ℕ) (z : ℝ × ℝ) := p.q z*|p.score z|^N
def majorant (N : ℕ) (C : ℝ) (z : ℝ × ℝ) := (C^N*2^N) * (p.q z+charge p N z)
def allowance (T m K C : ℝ) (N : ℕ) := (C^N*2^N)*(T^m*T+fee T m N K*T)

theorem charge_meas (N : ℕ) : Measurable (charge p N) :=
  p.measurable.mul ((continuous_abs.measurable.comp p.score_measurable).pow_const _)

theorem charge_line {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hi : Integrable (fun x => |p.score (t,x)|^(N:ℝ)) (ν t : Measure ℝ)) :
    Integrable (row (charge p N) t) ∧ (∫ x, charge p N (t,x)) = V5.scorePower p N t := by
  have hm : AEMeasurable (fun x => p.q (t,x)) volume :=
    (p.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hn := ae_of_all (volume : Measure ℝ) fun x => (p.positive _ ht x).le
  rw [← p.law t ht,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  constructor
  · exact hi.congr (ae_of_all _ fun x => by
      simp only [smul_eq_mul,ENNReal.toReal_ofReal (p.positive _ ht x).le,
        Real.rpow_natCast,row,charge])
  rw [V5.scorePower,← p.law t ht,integral_withDensity_ofReal _ _ hm hn]
  simp only [charge,Real.rpow_natCast]

theorem price_budget (ht : 0 < T) (hk : 0 ≤ K) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hj : (N:ℝ)/2 ≤ m)
    (h : V5.ScoreBands T N K (V5.scorePower p N))
    (hi : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (fun x => |p.score (t,x)|^(N:ℝ)) (ν t : Measure ℝ)) :
    Budget (plane (clock T m)) (majorant p N C) (allowance T m K C N) := by
  have hd := (clock_ae T m).mono fun _ ht => Ioo_subset_Ioc_self ht
  have hp := product_budget p.measurable
    (hd.mono fun t ht x => (p.positive t ht x).le)
    (hd.mono fun t ht => p.integrable t ht) (clock_one ht hm)
    (hd.mono fun t ht => p.mass t ht)
  have hh : ∀ᵐ t ∂clock T m, Integrable (fun x => |p.score (t,x)|^(N:ℝ)) (ν t : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) hi)
  have he := (hd.and hh).mono fun _ ht => charge_line p ht.1 ht.2
  have hg := product_budget (charge_meas p N)
    (hd.mono fun t ht x => mul_nonneg (p.positive _ ht x).le (pow_nonneg (abs_nonneg _) _))
    (he.mono fun _ ht => ht.1) (clock_score h ht hk hm hj) (he.mono fun _ ht => ht.2)
  exact (hp.add hg).scale (by positivity : 0 ≤ C^N*2^N)

end LogApprox
end
end LSV.Calibration.CIR
