/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedLog
import LSV.Calibration.CIR.RankCurrent
import LSV.Calibration.CIR.MeanLimit

/-!
# Pass the temporal score pairing to the physical conditional mean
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

theorem rankMean_first (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) (x : ℝ) :
    F.q.q (t,x) * F.rankMean n (t,x) = Physical.first (F.density n) (t,x) := by
  let s : D.Time := ⟨t,ht⟩
  exact (congrArg (F.q.q (t,x) * ·) (F.rankMean_eq n s x)).trans (F.first_fibre n s x).symm


open Physical

namespace Limit
variable {F} (L : F.Limit)

theorem mean_integral :
    Tendsto (fun n => ∫ z, F.rankMean (L.σ n) z ∂F.prices) atTop
      (𝓝 (∫ z, first L.p z ∂(D.model P).base)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [L.first_convergence.eventually (gt_mem_nhds he)] with n hn
  have hi : Integrable (first (L.pn n)) (D.model P).base :=
    (L.weighted_density.2.1 n).integral_prod_left
  have hj : Integrable (first L.p) (D.model P).base := L.weighted_density.1.integral_prod_left
  have hh : (∫ z, F.rankMean (L.σ n) z ∂F.prices) =
      ∫ z, first (L.pn n) z ∂(D.model P).base := by
    rw [prices,(Fisher.density_transfer F.q F.equation.1 _).2,base_plane]
    exact integral_congr_ae ((Fisher.dates D.T).mono fun z hz => F.rankMean_first _ hz z.2)
  rw [hh,Real.dist_eq,← integral_sub hi hj,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_lt hn

theorem signed_extraction (hw : F.U.mode = .plain) {β : Field}
    (hβ : Score.TimeScore D.T F.Z.Q β) :
    MemLp (fun z => log (mean L.p z)) 2 F.paid ∧
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => ∫ z, β z*F.rankLog (L.σ (k n)) z ∂F.paid) atTop
        (𝓝 (∫ z, β z*log (mean L.p z) ∂F.paid)) := by
  obtain ⟨B,hb,hh⟩ := F.rankLog_budget hw
  obtain ⟨k,hk,h⟩ := L.mean_subsequence
  have hl : ∀ᵐ z ∂F.paid, Tendsto (fun n => F.rankLog (L.σ (k n)) z) atTop
      (𝓝 (log (mean L.p z))) := by
    apply F.paid_ac.ae_le
    apply F.prices_ac.ae_le
    filter_upwards [h,dates D P] with z hz ht
    apply (hz.log (mean_pos _ _).ne').congr'
    refine Eventually.of_forall fun n => ?_
    change log (first (F.density (L.σ (k n))) (z.1,z.2) / F.q.q (z.1,z.2)) = _
    rw [← F.rankMean_first _ ht,mul_div_cancel_left₀ _ (F.q.positive _ ht _).ne']
    rfl
  have hu := Signed.pair_limit hb (F.paid_score hβ) (fun n => hh (L.σ (k n)))
    (mean_measurable L.measurable).log.aestronglyMeasurable hl
  exact ⟨hu.1,k,hk,hu.2.2⟩

end Limit

end Sequence

end
end LSV.Calibration.CIR
