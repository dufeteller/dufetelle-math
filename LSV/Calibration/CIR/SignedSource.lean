/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedLog
import LSV.Calibration.CIR.SignedHorizon

/-!
# A signed source at each finite rank, before any temporal Cauchy estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open V5.Parabolic (Field)

variable {K : ℝ≥0} {C δ : ℝ} {β : Field}


def work (β : Field) (n : ℕ) (z : ℝ × ℝ) :=
  z.1^F.m*(β z*F.rankLog n z)

def source (K : ℝ≥0) (C δ : ℝ) (β : Field) (n : ℕ) (t : ℝ) :=
  D.plainConstant P K F.m C F.α δ +
  D.heatFactor P F.m F.α δ*(∫ x, F.rankMean n (t,x) ∂(F.Z.Q t : Measure ℝ)) +
  D.mixedFactor P K δ*(t^F.m*Score.square F.Z.Q F.q.score t) +
  (∫ x, F.work β n (t,x) ∂(F.Z.Q t : Measure ℝ)) - 2*δ*F.spend n t

theorem work_integrable (hw : F.U.mode = .plain) (hβ : Score.TimeScore D.T F.Z.Q β) (n : ℕ) :
    Integrable (F.work β n) F.prices := by
  obtain ⟨_,_,hh⟩ := F.rankLog_budget hw
  exact (F.paid_transfer (fun z => β z*F.rankLog n z)).1.mp
    ((F.paid_score hβ).integrable_mul (hh n).1)

theorem signed_source (hw : F.U.mode = .plain) (hr : D.Spatial K) (hd : 0 < δ)
    (hc : 4*δ ≤ D.coercivity P) (hv : ∀ y > 0, F.B.drift y ≤ C)
    (hβ : Score.TimeScore D.T F.Z.Q β) (n : ℕ) :
    IntegrableOn (F.source K C δ β n) (Ioc 0 D.T) ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 D.T), ∀ ht : s ∈ Ioc 0 D.T,
      (F.J n).flux (F.u n) ⟨s,ht⟩ ≤ F.source K C δ β n s := by
  obtain ⟨hq,hi⟩ := Score.score_square (D.target P) F.q F.equation F.power
  have hm := (F.price_integral (F.rankMean_budget n).1).1
  have hj := (F.price_integral (F.work_integrable hw hβ n)).1
  have hs : IntegrableOn (F.spend n) (Ioc 0 D.T) := (F.valid n).2.2.2.1
  refine ⟨((((integrable_const _).add (hm.const_mul _)).add (hi.const_mul _)).add hj).sub
    (hs.const_mul _),?_⟩
  filter_upwards [hq,hβ.reaction D P F.equation] with s hst hprice ht
  let t : D.Time := ⟨s,ht⟩
  have hh := (F.A n).signed_budget D F.q F.m (F.dual n t) t F.B F.polynomial hw hr
    hd hc F.power F.positive (lt_min F.shape (F.plain hw)) hv hst.1 hst.2
    (hprice ht _ (F.A n) hw (D.temp F.m t) (F.dual n t))
  have he : F.spend n s =
      ∫ x, (F.A n).plainAt D F.m (F.dual n t) t F.B x ∂(F.Z.Q s : Measure ℝ) := by
    refine (F.spend_eq n t).trans ?_
    unfold sectionCost
    rw [hw]
    rfl
  change (F.A n).meanRate D (Q := F.Z.Q) (F.dual n t) t F.m ≤ F.source K C δ β n s
  rw [source,he,le_sub_iff_add_le]
  simp only [work,rankLog,rankMean,Market.date,dite_eq_left ht]
  rw [integral_const_mul,← mul_assoc (D.mixedFactor P K δ) (s^F.m) _]
  exact hh.2

end Sequence

end
end LSV.Calibration.CIR
