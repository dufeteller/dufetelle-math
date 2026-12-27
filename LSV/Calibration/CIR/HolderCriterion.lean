/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeMerge
import LSV.Calibration.CIR.FluxUniform

/-!
# The spatial Hölder hypothesis implies the full weighted flux criterion (6.3)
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

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}

open Flux (line cost)
variable {W V : ℕ → Field}


include H hQ in
theorem approximation (h : SpatialHolder D.T D.a s) (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hm : 2 < (m:ℝ)) (hg : 1/2 + 1/(m:ℝ) < s) :
    Nonempty (Flux.Approximation D.T Q (Score.J D P) m) := by
  obtain ⟨d,M,hd,hM,hu⟩ := pair_bounds H P hQ h hs (by linarith : 1 < (m:ℝ))
  have hm' : 2 < m := by exact_mod_cast hm
  obtain ⟨B,_,hb⟩ := blocks H P hQ hm'.le (by linarith [hs.1]) hd hM hu
  obtain ⟨hi,hj⟩ := initial_power H P hQ hm
  exact merge (U := approx Q P.q (Score.J D P) d) (Y := diff Q P.q (Score.J D P) d)
    D.T_pos P hm hg hi hj hb

theorem exponent_exists (hs : 1/2 < s) :
    ∃ m : ℕ, 2 < (m:ℝ) ∧ 1/2+1/(m:ℝ) < s := by
  have hp := sub_pos.mpr hs
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (1/(s-1/2)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  have h₃ : 0 < (m:ℝ) := by linarith
  refine ⟨m,h₁,?_⟩
  have hh : 1/(m:ℝ) < s-1/2 := by
    rw [div_lt_iff₀ h₃,mul_comm]
    exact (div_lt_iff₀ hp).mp h₂
  linarith

theorem criterion (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (h : SpatialHolder D.T D.a s) (hs : s ∈ Ioo (1/2:ℝ) 1) :
    ∃ m : ℕ, 2 ≤ m ∧ 1/2+1/(m:ℝ) < s ∧ Flux.Criterion D P μ m := by
  obtain ⟨m,hm,hg⟩ := exponent_exists hs.1
  obtain ⟨q,_⟩ := ((D.target P).scalar_proposition μ).2
  have hQ : PriceEquation (D.data P).a (D.data P).T ((D.target P).prices μ) :=
    Classical.choose_spec ((D.target P).coupling μ)
  have hm' : 2 < m := by exact_mod_cast hm
  exact ⟨m,hm'.le,hg,q,approximation (D.target P) q hQ h hs hm hg⟩

end Morrey

end
end LSV.Calibration.CIR
