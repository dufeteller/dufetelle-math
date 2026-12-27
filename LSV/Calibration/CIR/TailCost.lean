/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Series

/-!
# Integrating the tail series for the first-moment construction
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Plain.Scales
variable (S : Scales) {y : ℝ}

variable {μ : ProbabilityMeasure (ℝ × ℝ)}
  (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
  (hb : ∀ n, (∫ w, ramp (S.R n) w.2 ∂(μ : Measure (ℝ × ℝ))) ≤ (1/2:ℝ)^(n+1))

include hy hi hb in
theorem tails :
    Integrable (fun w => S.series ramp w.2) (μ : Measure (ℝ × ℝ)) ∧
    (∫ w, S.series ramp w.2 ∂(μ : Measure (ℝ × ℝ))) ≤ 1 := by
  let F (i : ℕ) (w : ℝ × ℝ) := ramp (S.R i) w.2
  have hm (i : ℕ) : Measurable (F i) := (ramp_continuous _).measurable.comp measurable_snd
  have hp (i : ℕ) : 0 ≤ᵐ[(μ : Measure (ℝ × ℝ))] F i := hy.mono fun _ hw => ramp_nonneg _ hw
  have hf (i : ℕ) : Integrable (F i) (μ : Measure (ℝ × ℝ)) := by
    refine hi.mono' (hm i).aestronglyMeasurable ?_
    filter_upwards [hy,hp i] with w hw hn
    rw [Real.norm_of_nonneg hn]
    exact ramp_upper _ hw
  have hs (w : ℝ × ℝ) : Summable (fun i => F i w) :=
    S.summable (f := ramp) (fun _ hr _ hu => ramp_zero hr hu.le) w.2
  have hn : 0 ≤ᵐ[(μ : Measure (ℝ × ℝ))] (fun w => S.series ramp w.2) :=
    hy.mono fun w hw => tsum_nonneg fun _ => ramp_nonneg _ hw
  have hs' : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)) 1 := by
    have h := (hasSum_geometric_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right (1/2)
    norm_num [pow_succ] at h ⊢
    exact h
  have he : (∫⁻ w, ENNReal.ofReal (S.series ramp w.2) ∂(μ : Measure (ℝ × ℝ))) ≤ 1 := by
    calc
      _ = ∫⁻ w, ∑' i, ENNReal.ofReal (F i w) ∂(μ : Measure (ℝ × ℝ)) := by
        apply lintegral_congr_ae
        filter_upwards [hy] with w hw
        exact ENNReal.ofReal_tsum_of_nonneg (fun _ => ramp_nonneg _ hw) (hs w)
      _ = ∑' i, ∫⁻ w, ENNReal.ofReal (F i w) ∂(μ : Measure (ℝ × ℝ)) :=
        lintegral_tsum (fun i => (hm i).ennreal_ofReal.aemeasurable)
      _ ≤ ∑' i : ℕ, ENNReal.ofReal ((1/2:ℝ)^(i+1)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ofReal_integral_eq_lintegral_ofReal (hf i) (hp i)]
        exact ENNReal.ofReal_le_ofReal (hb i)
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs'.summable,hs'.tsum_eq,
          ENNReal.ofReal_one]
  have hme : Measurable (fun w : ℝ × ℝ => S.series ramp w.2) :=
    Measurable.tsum hm
  refine ⟨⟨hme.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (he.trans_lt ENNReal.one_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hme.aestronglyMeasurable]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top he

include hy hi hb in
theorem initial :
    S.potential.Initial μ ∧ (∫ w, S.U w.2 ∂(μ : Measure (ℝ × ℝ))) ≤
      2 + ∫ w, w.2 ∂(μ : Measure (ℝ × ℝ)) := by
  obtain ⟨ht,he⟩ := S.tails hy hi hb
  have hh : Integrable (fun w => 1+w.2) (μ : Measure (ℝ × ℝ)) := (integrable_const _).add hi
  refine ⟨⟨hy,hh.add ht⟩,?_⟩
  unfold U
  rw [integral_add hh ht,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul]
  linarith

end Plain.Scales

end
end LSV.Calibration.CIR
