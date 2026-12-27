/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ScoreSquare

/-!
# Global unweighted dissipation from the temporal score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Market
variable (D : Market) (P : Parameters)

def temporalFactor (m : ℕ) (α δ : ℝ) :=
  D.heatFactor P m α δ + δ*P.ν^2*D.T^m

def temporalSource {Q : ℝ → ProbabilityMeasure ℝ} (q : LSV.Interval.PriceDensity D.T Q)
    (β : ℝ × ℝ → ℝ) (K : ℝ≥0) (m : ℕ) (C α δ s : ℝ) :=
  D.plainConstant P K m C α δ + D.mixedFactor P K δ*(s^m*Score.square Q q.score s) +
    (s^m*Score.square Q β s)/(δ*P.ν^2)

end Market

namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ) (u : ℝ → ι → ℝ) (B : Barrier J.A.P J.A.U)

def plainDrain := J.average (fun z => J.A.plainAt J.D J.m (J.dualPath u z.1) z.1 B z.2)

theorem plainDrain_measurable (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hp : B.Polynomial) : Measurable (J.plainDrain u B) := by
  have hd : Continuous (J.dualPath u) :=
    J.continuous.comp (continuous_id.prodMk (hu.comp continuous_subtype_val))
  have hz : Measurable (fun z : J.D.Time × ℝ =>
      (J.D.temp J.m z.1,J.dualPath u z.1,z.2)) :=
    (((J.D.temp_continuous J.m).comp continuous_fst).prodMk
      ((hd.comp continuous_fst).prodMk continuous_snd)).measurable
  apply J.average_measurable hQ
  exact ((measurable_subtype_coe.comp measurable_fst).pow_const J.m).mul
    ((J.A.measurable_X.add (J.A.measurable_I B hp)).comp hz)

theorem plain_horizon (q : LSV.Interval.PriceDensity J.D.T J.Z.Q)
    (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hs : J.Solves u J.D.T) (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ)
    (hp : B.Polynomial) (hw : J.A.U.mode = .plain) {K : ℝ≥0}
    (hr : J.D.Spatial K) {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ J.D.coercivity J.A.P)
    (hm : 2 ≤ J.m) {α C : ℝ} (hα : 0 < α) (ha : α < min J.A.P.ν (1/2))
    (hv : ∀ y > 0, B.drift y ≤ C)
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore J.D.T J.Z.Q β) :
    let k := J.D.temporalFactor J.A.P J.m α δ
    let r := J.D.temporalSource J.A.P q β K J.m C α δ
    IntegrableOn (J.plainDrain u B) (Ioc 0 J.D.T) ∧
    ∀ t : J.D.Time, J.stock u t + (∫ s in Ioc 0 J.D.T, J.plainDrain u B s) ≤
      J.D.ceiling J.A.P J.A.U μ J.m k δ r := by
  intro k r
  have hk : 0 ≤ k := add_nonneg (J.D.heatFactor_nonneg J.A.P J.m α hd)
    (mul_nonneg (mul_nonneg hd.le (sq_nonneg _)) (pow_nonneg J.D.pos.le J.m))
  obtain ⟨hq,hi⟩ := Score.score_square (J.D.target J.A.P) q hQ hm
  have hj : IntegrableOn r (Ioc 0 J.D.T) :=
    ((integrable_const _).add (hi.const_mul _)).add ((Score.raise_power hm hβ.budget).div_const _)
  have hg (s : ℝ) : 0 ≤ J.plainDrain u B s :=
    J.average_nonneg (fun z => mul_nonneg (pow_nonneg z.1.2.1.le J.m)
      (J.A.plainFisher_nonneg B _)) s
  refine J.horizon u hQ hu hs h₀ hμ hk hd hj (J.plainDrain_measurable u B hQ hu hp) hg ?_
  filter_upwards [hq,hβ.fibre,hβ.reaction J.D J.A.P hQ] with s hst hb hprice
  intro ht
  let t : J.D.Time := ⟨s,ht⟩
  have hh := J.A.temporal_budget J.D q J.m (J.dualPath u t) t B hp hw hr hd hc hm hα ha hv
    hst.1 hst.2 hb (hprice ht ι J.A hw (J.D.temp J.m t) (J.dualPath u t))
  rw [J.flux_meanRate,plainDrain,average,extend,dite_eq_left ht]
  exact hh.2

end Scheme

end
end LSV.Calibration.CIR
