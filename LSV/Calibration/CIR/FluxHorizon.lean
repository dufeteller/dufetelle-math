/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxBudget

/-!
# Global unweighted dissipation under the dyadic flux criterion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Market
variable (D : Market) (P : Parameters)

def fluxFactor (m : ℕ) (α δ : ℝ) :=
  D.heatFactor P m α δ + δ*D.T^m

def fluxSource {Q : ℝ → ProbabilityMeasure ℝ} (q : LSV.Interval.PriceDensity D.T Q)
    (R : ℝ → ℝ) (K : ℝ≥0) (m : ℕ) (C α δ s : ℝ) :=
  D.plainConstant P K m C α δ + D.mixedFactor P K δ*(s^m*Score.square Q q.score s) +
    R s

end Market

namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ) (u : ℝ → ι → ℝ) (B : Barrier J.A.P J.A.U)

theorem flux_horizon (q : LSV.Interval.PriceDensity J.D.T J.Z.Q)
    (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hs : J.Solves u J.D.T) (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ)
    (hp : B.Polynomial) (hw : J.A.U.mode = .plain) {K : ℝ≥0}
    (hr : J.D.Spatial K) {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ J.D.coercivity J.A.P)
    (hm : 2 ≤ J.m) {α C : ℝ} (hα : 0 < α) (ha : α < min J.A.P.ν (1/2))
    (hv : ∀ y > 0, B.drift y ≤ C)
    (G : Flux.Approximation J.D.T J.Z.Q (Score.J (J.D.data J.A.P) q) J.m) :
    let k := J.D.fluxFactor J.A.P J.m α δ
    let r := J.D.fluxSource J.A.P q (G.remainder J.A.P δ) K J.m C α δ
    IntegrableOn (J.plainDrain u B) (Ioc 0 J.D.T) ∧
    ∀ t : J.D.Time, J.stock u t + (∫ s in Ioc 0 J.D.T, J.plainDrain u B s) ≤
      J.D.ceiling J.A.P J.A.U μ J.m k δ r := by
  intro k r
  have hk : 0 ≤ k := add_nonneg (J.D.heatFactor_nonneg J.A.P J.m α hd)
    (mul_nonneg hd.le (pow_nonneg J.D.pos.le J.m))
  obtain ⟨hq,hi⟩ := Score.score_square (J.D.target J.A.P) q hQ hm
  obtain ⟨hl,he⟩ := Flux.lemma_four J.D J.A.P G hd
  have hj : IntegrableOn r (Ioc 0 J.D.T) :=
    ((integrable_const _).add (hi.const_mul _)).add hl
  have hg (s : ℝ) : 0 ≤ J.plainDrain u B s :=
    J.average_nonneg (fun z => mul_nonneg (pow_nonneg z.1.2.1.le J.m)
      (J.A.plainFisher_nonneg B _)) s
  refine J.horizon u hQ hu hs h₀ hμ hk hd hj (J.plainDrain_measurable u B hQ hu hp) hg ?_
  filter_upwards [hq,Score.good (J.D.target J.A.P) q hQ,G.initial,he] with s hst hgood hJ hprice
  intro ht
  let t : J.D.Time := ⟨s,ht⟩
  have hh := J.A.flux_budget J.D q J.m (J.dualPath u t) t B hp hw hr hd hc hm hα ha hv
    hst.1 hst.2 hgood hJ.1 (hprice ht ι J.A rfl B hp hw (J.dualPath u t))
  rw [J.flux_meanRate,plainDrain,average,extend,dite_eq_left ht]
  exact hh

end Scheme

end
end LSV.Calibration.CIR
