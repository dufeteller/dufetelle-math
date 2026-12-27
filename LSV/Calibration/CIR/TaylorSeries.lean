/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorFatou

/-!
# Uniform control of the tail of the dyadic flux expansion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}


variable {G : ℕ → Field} {A : ℝ≥0∞}

theorem finite_tail (hp : 1 ≤ p) (hs : 0 < s) (hq : Measurable q)
    (hh : ∀ t ∈ Ioc τ (2*τ), ∀ x, 0 ≤ q (t,x))
    (hg : ∀ n, Measurable (G n)) (hc : ∀ n, bandCost τ p q (stepField s G n) ≤ A)
    (n j : ℕ) (hn : n ≤ j) :
    bandCost τ p q (residual s G n (G j)) ≤ A := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction l generalizing n with
  | zero =>
    simp [bandCost,payment,scoreCost,residual,Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  | succ l ih =>
    rw [residual_cons hs]
    refine convex_budget hp (Ioo_subset_Icc_self (ratio_range hs)) hq
      (((hg _).sub (hg _)).div_const _) (((hg _).sub (hg _)).div_const _) hh (hc n) ?_
    rw [show n+l.succ=n+1+l by omega]
    exact ih _

theorem series (hp : 1 ≤ p) (hs : 0 < s) (hq : Measurable q)
    (hh : ∀ t ∈ Ioc τ (2*τ), ∀ x, 0 ≤ q (t,x))
    (hg : ∀ n, Measurable (G n)) (hc : ∀ n, bandCost τ p q (stepField s G n) ≤ A)
    {ns : ℕ → ℕ} (hm : StrictMono ns)
    (hf : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), ∀ᵐ x ∂volume,
      Tendsto (fun n => G (ns n) (t,x)) atTop (𝓝 (f (t,x)))) (n : ℕ) :
    bandCost τ p q (residual s G n f) ≤ A := by
  refine band_fatou (G := fun j => residual s G n (G (ns j))) (zero_le_one.trans hp) hq
    (fun j => ((hg _).sub (hg _)).div_const _) ?_ ?_
  · filter_upwards [hf] with t ht
    filter_upwards [ht] with x hx using (hx.sub_const _).div_const _
  filter_upwards [hm.tendsto_atTop (eventually_ge_atTop n)] with j hj
  exact finite_tail hp hs hq hh hg hc _ _ hj

end Morrey

end
end LSV.Calibration.CIR
