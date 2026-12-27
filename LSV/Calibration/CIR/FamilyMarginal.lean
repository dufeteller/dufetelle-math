/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyBalance

/-!
# Identification and strong convergence of the regularized price densities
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

variable (q : PriceDensity D.T ((D.target P).prices μ))


theorem marginal_eq :
    Physical.marginal H.p =ᵐ[(D.model P).base] q.q := by
  have hm : Measurable (Physical.marginal H.p) :=
    H.measurable.stronglyMeasurable.integral_prod_right'.measurable
  rw [Model.base_eq]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm q.measurable)).mpr
  filter_upwards [H.slices,(D.model P).slice_integrable H.density.1,(D.model P).ae_clock]
    with t ht ht' hd
  have he : volume.withDensity (fun x => ENNReal.ofReal (Physical.marginal H.p (t,x))) =
      volume.withDensity (fun x => ENNReal.ofReal (q.q (t,x))) := by
    have hu := (D.model P).slice_marginal H.measurable ht' (ae_of_all _ fun _ => H.nonnegative _)
    rw [q.law _ hd,← L.projected (t := t) ⟨hd.1.le,hd.2⟩,ProbabilityMeasure.toMeasure_map,ht]
    exact hu.symm
  have ha := (withDensity_eq_iff_of_sigmaFinite
    (hm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
    (q.continuous _ hd).measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [ha] with x hx
  have hn : 0 ≤ Physical.marginal H.p (t,x) := integral_nonneg fun _ => H.nonnegative _
  exact (ENNReal.toReal_ofReal hn).symm.trans
    ((congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (q.positive _ hd _).le))

abbrev qn (L : F.Narrow) (n : ℕ) := (F.q (L.σ n)).q

include H in
theorem price_L1 :
    Tendsto (fun n => ∫ z, |qn L n z-q.q z| ∂(D.model P).base) atTop (𝓝 0) := by
  apply (LSV.marginal_L1_tendsto _ _ H.density.2.1 H.density.1 H.density.2.2).congr'
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  have he : Physical.marginal (pn L n) =ᵐ[(D.model P).base] qn L n :=
    (F.U _).h.marginal_eq
  filter_upwards [H.marginal_eq q,he] with z hz hz'
  exact congrArg abs (congrArg₂ (· - ·) hz' hz)

include H in
theorem price_subsequence :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ z ∂(D.model P).base,
      Tendsto (fun n => qn L (k n) z) atTop (𝓝 (q.q z)) := by
  have he (n) : Physical.marginal (pn L n) =ᵐ[(D.model P).base] qn L n :=
    (F.U _).h.marginal_eq
  exact LSV.exists_subsequence_ae_of_L1 _ _ (fun n =>
    (H.density.2.1 n).integral_prod_left.congr (he n))
    (H.density.1.integral_prod_left.congr (H.marginal_eq q)) (H.price_L1 q)
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
