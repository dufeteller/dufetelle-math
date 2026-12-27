/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingDefect

/-!
# Time score of a price law with a Lipschitz-in-time representative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}

namespace Transport
variable (A : Transport d)


theorem combined {l U a M p S W X XX R V C D : ℝ} (hl : 0 < l)
    (hk : κ ≤ l) (ha : l ≤ a) (ha' : κ ≤ 2/a)
    (hm : 0 ≤ M) (hs : 0 ≤ S) (hw : S ≤ W)
    (hp : l*M ≤ p) (hx : |X| ≤ C*S) (hc : 0 ≤ C)
    (hv : |V-a*R| ≤ D*W) (he : XX = 2*R-X)
    (hb : U = max C (max D (C+2/l*D))) :
    Dominated κ U M S W p X XX V R := by
  subst U
  have hp' := hl.trans_le ha
  have hn := hs.trans hw
  refine ⟨(mul_le_mul_of_nonneg_right hk hm).trans hp,
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hs),⟨a,hk.trans ha,
      hv.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right ..)) hn)⟩,
    ⟨2/a,ha',?_⟩⟩
  rw [show XX - 2/a * V = -(X+2/a*(V-a*R)) by rw [he]; field_simp; ring,abs_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < 2/a by positivity)]
  have hi := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ) by norm_num) hl ha
  refine (add_le_add (hx.trans (mul_le_mul_of_nonneg_left hw hc))
    (mul_le_mul hi hv (abs_nonneg _) (by positivity))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hn

include H q hQ A in
theorem score : ∃ β : Field, Score.TimeScore d.T Q β := by
  obtain ⟨C,hc,hu⟩ := A.temporal.bound
  obtain ⟨D,hd,hv⟩ := A.spatial.bound
  let k := min H.amin (min 1 (2/H.amax))
  let c := Score.constant H + |H.amax|
  let e := budget H C D
  have hk : 0 < k := lt_min H.amin_pos (floor_pos H)
  refine time_score H q hQ A.mult (B := max c (max e (c+2/H.amin*e))) hk fun δ hδ =>
    ⟨_,_,_,_,A.regular H q hQ hδ,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((sections H q hQ).and A.agree)]
    with ⟨t,x⟩ ht
  obtain ⟨h,ha⟩ := ht
  have hb := H.bounds t (Ioc_subset_Icc_self h.good.1) x
  have hh : k ≤ 2/d.a (t,x) := (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_left (by norm_num) (H.amin_pos.trans_le hb.1) hb.2))
  refine combined H.amin_pos (min_le_left _ _) hb.1 hh (base_nonneg hδ Q _)
    (small_nonneg hδ q _) (small_le_large h hδ x) (A.lower H h ha hδ x)
    (A.gradient H h ha hδ x) (add_nonneg (constant_nonneg H) (abs_nonneg _))
    (A.velocity_bound H h ha hc hd hu hv hδ x) (A.rate_identity H h ha δ x) rfl

end Transport

end Fisher

end
end LSV.Calibration.CIR
