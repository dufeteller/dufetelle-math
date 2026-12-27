/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyPrice

/-!
# Divergence identity for arbitrary smooth compact spatial tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}


open V5 (weighted_eq)
def plain (Q : ℝ → ProbabilityMeasure ℝ) (k : ℝ → ℝ) := averageLaw Q k (fun _ => 1)

theorem smooth (hQ : PriceEquation f T Q) (H : Elliptic f T)
    (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    plain Q k (t,x) - plain Q k (s,x) =
      ∫ v in s..t, weighted Q H.coeff (deriv (k)) (v,x) := by
  have hr : HasCompactSupport (fun y => k (x-y)) := by
    let e : ℝ ≃ₜ ℝ :=
      { toFun := fun t => x-t
        invFun := fun t => x-t
        left_inv := fun _ => sub_sub_cancel _ _
        right_inv := fun _ => sub_sub_cancel _ _
        continuous_toFun := continuous_const.sub continuous_id
        continuous_invFun := continuous_const.sub continuous_id }
    exact hk.comp_homeomorph e
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hb := weighted_bdd hQ.1 hd hk.deriv H.coeff_bdd
  have he (u : ℝ) (hu : u ∈ Icc 0 T) :
      plain Q k (u,x) = plain Q k (0,x) +
        ∫ v in 0..u, weighted Q H.coeff (deriv k) (v,x) := by
    simp only [plain,averageLaw,scalarMeasureConvolution,mul_one]
    rw [hQ.2 (fun y => k (x-y)) (hc.comp (contDiff_const.sub contDiff_id)) hr u hu]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun v hv => (weighted_eq H hc hk Q ⟨hv.1,hv.2.trans hu.2⟩ x).symm
  rw [he t ht,he s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hb.vertical x 0 s) (hb.vertical x s t),
    add_sub_cancel_left]

theorem flow (H : Elliptic f T) (hQ : PriceEquation f T Q) (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k)
    (hr : 0 < r) (ht : z.1-r^2 > 0) (ht' : z.1 ≤ T) :
    ∃ U : Flow, U.g = (fun w => r*plain Q (deriv k) (zoom z r w)) ∧
      U.u = plain Q k ∘ zoom z r ∧
      U.v = (fun w => r*weighted Q H.coeff k (zoom z r w)) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hs (s : ℝ) (hh : s ∈ Icc (z.1-r^2) z.1) : s ∈ Icc 0 T :=
    ⟨ht.le.trans hh.1,hh.2.trans ht'⟩
  let U := rescale z hr r
    (average_bdd hQ.1 hc.continuous hk (Bdd.const 1))
    (average_bdd hQ.1 hd.continuous hk.deriv (Bdd.const 1))
    (weighted_bdd hQ.1 hc hk H.coeff_bdd)
    (weighted_bdd hQ.1 hd hk.deriv H.coeff_bdd)
    (plain_continuous hQ.1 hd hk.deriv)
    (fun t => continuous_iff_continuousAt.mpr fun x =>
      (weighted_dx Q hd hk.deriv H.coeff_bdd t x).continuousAt)
    (average_dx Q hc hk (Bdd.const 1)) (weighted_dx Q hc hk H.coeff_bdd)
    (fun s hs' t ht'' => smooth hQ H hc hk (hs s hs') (hs t ht''))
  refine ⟨U,rfl,?_,rfl⟩
  funext w
  change r/r * plain Q k (zoom z r w) = plain Q k (zoom z r w)
  rw [div_self hr.ne',one_mul]


end Morrey

end
end LSV.Calibration.CIR
