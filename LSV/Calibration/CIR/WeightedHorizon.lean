/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Horizon

/-!
# Weighted dissipation up to time zero at every rank
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

variable (u : ℝ → ι → ℝ) (B : Barrier J.A.P J.A.U)

def weightedDrain (α b : ℝ) := J.average (fun z =>
  J.A.weightedAt J.D B (J.dualPath u z.1) z.1 α b z.2)

theorem weightedDrain_measurable (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hp : B.Polynomial) {α b : ℝ} (ha : α < J.A.P.ν) (hb : 0 < b) :
    Measurable (J.weightedDrain u B α b) := by
  have hd : Continuous (J.dualPath u) :=
    J.continuous.comp (continuous_id.prodMk (hu.comp continuous_subtype_val))
  have hz : Measurable (fun z : J.D.Time × ℝ =>
      (J.D.temp 2 z.1,J.dualPath u z.1,z.2)) :=
    (((J.D.temp_continuous 2).comp continuous_fst).prodMk
      ((hd.comp continuous_fst).prodMk continuous_snd)).measurable
  apply J.average_measurable hQ
  exact ((J.A.continuous_cost ha hb).measurable.comp hz).add
    (((measurable_subtype_coe.comp measurable_fst).pow_const (2:ℕ)).mul
      ((J.A.measurable_dissipation B hp).comp hz))

theorem flux_meanRate (t : J.D.Time) : J.flux u t =
    J.A.meanRate J.D (Q := J.Z.Q) (J.dualPath u t) t J.m := rfl

theorem weighted_horizon (q : LSV.Interval.PriceDensity J.D.T J.Z.Q)
    (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hs : J.Solves u J.D.T) (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ)
    (hm : J.m = 2) (hp : B.Polynomial) (hw : J.A.U.mode = .weighted)
    {α b C c ε : ℝ} (hα : 0 < α) (hν : α < J.A.P.ν) (hb : 0 < b)
    (hε : 0 < ε) (hc : 2*ε ≤ c) (hd : 2*ε ≤ J.D.coercivity J.A.P)
    (hv : ∀ y > 0, B.drift y ≤ C-c*Weighted.R α b y)
    {F : ℝ → ℝ} (hi : IntegrableOn F (Ioc 0 J.D.T))
    (hf : ∀ᵐ s ∂volume.restrict (Ioc 0 J.D.T), ∀ ht : s ∈ Ioc 0 J.D.T,
      let t : J.D.Time := ⟨s,ht⟩
      let v := J.dualPath u t
      Integrable (J.A.sourceAt J.D q v t) (J.Z.Q s : Measure ℝ) ∧
      (∫ x, J.A.sourceAt J.D q v t x ∂(J.Z.Q s : Measure ℝ)) ≤ ε*J.D.H.lo *
        ((∫ x, (J.A.slice (J.D.temp 2 t,v,x)).total α b ∂(J.Z.Q s : Measure ℝ))-1) + F s) :
    let r (s : ℝ) := C+c+J.D.mixedCost J.A.P + F s/(4*J.D.H.lo)
    IntegrableOn (J.weightedDrain u B α b) (Ioc 0 J.D.T) ∧
    ∀ t : J.D.Time, J.stock u t + (∫ s in Ioc 0 J.D.T, J.weightedDrain u B α b s) ≤
      J.D.ceiling J.A.P J.A.U μ 2 (J.D.growthCost J.A.P α ε) (ε/2) r := by
  intro r
  have hr : IntegrableOn r (Ioc 0 J.D.T) :=
    (integrable_const _).add (hi.div_const _)
  have hg (s : ℝ) : 0 ≤ J.weightedDrain u B α b s :=
    J.average_nonneg (fun _ => J.A.weightedLoss_nonneg _ B hν hb _) s
  rw [← hm]
  refine J.horizon u hQ hu hs h₀ hμ (J.D.growthCost_pos J.A.P α hε).le
    (half_pos hε) hr (J.weightedDrain_measurable u B hQ hu hp hν hb) hg ?_
  filter_upwards [hf,Score.good (J.D.target J.A.P) q hQ] with s hst hgood
  intro ht
  let t : J.D.Time := ⟨s,ht⟩
  have h := J.A.absorb_source J.D B q (J.dualPath u t) t hp hw hgood hα hν hb
    hε hc hd hv (hst ht).1 (hst ht).2
  rw [J.flux_meanRate,spending,hm,weightedDrain,average,extend,dite_eq_left ht]
  exact h.2

end Scheme

end
end LSV.Calibration.CIR
