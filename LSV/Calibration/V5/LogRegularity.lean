/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.MeanLimit

/-!
# Lemma 4 on the selected V5 limit for every allowed exponent
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model point)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


variable {F} (R : F.Limit)

theorem Limit.log_regular (hd : F.FiniteDissipation) {δ K r : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hr : B.Allows r) :
    Interval.LogRegular d.T (d.denominator R.p) δ K r := by
  obtain ⟨j,_,hj⟩ := R.mean_limit
  obtain ⟨C,hC,hE⟩ := F.log_strip hd hr hδ K
  obtain ⟨c,hc,hq⟩ := H.strip F.eq Y.q (R := K) hδ
  choose G hG h using F.lm_primitive
  have ht := d.scalarModel.late_le hδ.le
  have ht' : ∀ᵐ t ∂d.scalarModel.late δ, t ∈ Ioc 0 d.T ∧ B.PriceTime t :=
    ae_mono ht (d.scalarModel.ae_clock.and B.price_times)
  apply strip_log_limit hK hr.1 hc (q := Y.q.q) (d.denom_measurable R.measurable)
    (fun n => G (j n)) (fun n => F.ld (j n)) (fun n => hG _) (fun n => F.ld_meas _) _ _ hC
  · intro n
    refine le_trans ?_ (hE (j n))
    apply lintegral_mono_ae
    filter_upwards [ht'] with t hh
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (s := Icc (-K) K) (h (j n) t hh.1 hh.2).1] with x hx
    dsimp only [logEnergy]
    rw [← hx,ENNReal.ofReal_add (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hr.1.le),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hr.1.le)]
  · filter_upwards [ht'] with t hh
    exact fun n x _ => (h (j n) t hh.1 hh.2).2 _ _
  filter_upwards [ht',ae_mono ht hj,ae_restrict_mem measurableSet_Icc] with t hh htj hδ'
  have he : ∀ᵐ x ∂volume, ∀ n : ℕ, F.lm n (t,x) = G n (t,x) :=
    ae_all_iff.mpr fun n => (h n t hh.1 hh.2).1
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae he,
    ae_restrict_of_ae htj] with x hx he' htj'
  exact ⟨hq _ hδ' _ hx,d.denom_positive _ _,htj'.congr' (Eventually.of_forall fun n =>
    congrArg exp (he' (j n)))⟩

end Sequence
end
end LSV.Calibration.V5
