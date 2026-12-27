/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyFlux

/-!
# Passing the joint equation to the limit at every time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))


open V5 (dx dy boundedTest priceTest factorTest)
open V5.Tests (value continuous_value)
open Physical

include hi

theorem first_convergence :
    Integrable (Physical.first H.p) (D.model P).base ∧
    (∀ n, Integrable (Physical.first (pn L n)) (D.model P).base) ∧
    Tendsto (fun n => ∫ z, |Physical.first (pn L n) z-Physical.first H.p z| ∂(D.model P).base)
      atTop (𝓝 0) :=
  ⟨(H.weighted_density hi).1.integral_prod_left,
    fun n => ((H.weighted_density hi).2.1 n).integral_prod_left,
    LSV.marginal_L1_tendsto _ _ (H.weighted_density hi).2.1
      (H.weighted_density hi).1 (H.weighted_density hi).2.2⟩

theorem tilted_limit :
    Strong (D.model P).cylinder (fun n => tilted (pn L n)) (tilted H.p) := by
  simp_rw [← calibrated_eq D P]
  exact (H.calibrated hi).1

theorem current (g : smoothCompactTests) :
    Strong (D.model P).cylinder (fun n => (dataAt L n).current (pn L n) g)
      ((D.data P).current H.p g) := by
  obtain ⟨ha,hb,he,hm⟩ := H.generator_fluxes hi
  exact (((V5.Tests.strong ha (priceTest g)).plus (V5.Tests.strong hb (boundedTest (dy g)))).plus
    (V5.Tests.strong he (factorTest g))).plus (V5.Tests.strong hm (boundedTest (dy (dx g))))

theorem equation (g : smoothCompactTests) (ht : t ∈ Icc 0 D.T) :
    value g (L.law t) = (D.data P).rhs μ H.p g t := by
  have he : Tendsto (fun n => (dataAt L n).rhs μ (pn L n) g t) atTop
      (𝓝 ((D.data P).rhs μ H.p g t)) :=
    ((H.current hi g).primitive.tendsto_at ht).const_add (value g μ)
  have hl : Tendsto (fun n => value g (F.ν (L.σ n) t)) atTop
      (𝓝 (value g (L.law t))) :=
    (continuous_value g).continuousAt.tendsto.comp (L.narrow t ht)
  refine tendsto_nhds_unique (hl.congr' ?_) he
  refine Eventually.of_forall fun n => ?_
  let U := F.U (L.σ n)
  exact (U.h.balance U.core g ht).trans (U.h.rhs_eq g ht).symm
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
