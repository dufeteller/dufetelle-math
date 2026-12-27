/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorGap

/-!
# Combining displacements in the two spatial coordinates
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


theorem gap_neg (n : ℕ) (v : ℝ × ℝ) (t : D.Time) : F.gap n (-v) t = F.gap n v t := by
  have hp := F.planeDensity_integrable n t
  have hi := ((global_spatial_translation_integrable _ hp (-v)).1.sub hp).abs
  refine (global_spatial_translation_integrable _ hi v).2.symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Pi.sub_apply,add_neg_cancel_right]
    exact abs_sub_comm _ _)

theorem gap_subadd (n : ℕ) (u v : ℝ × ℝ) (t : D.Time) :
    F.gap n (u+v) t ≤ F.gap n u t + F.gap n v t := by
  have hp := F.planeDensity_integrable n t
  have hi (w) := ((global_spatial_translation_integrable _ hp w).1.sub hp).abs
  obtain ⟨hj,he⟩ := global_spatial_translation_integrable _ (hi u) v
  refine (integral_mono (hi (u+v)) (hj.fun_add (hi v)) (fun z => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply,add_comm u v,← add_assoc]
    exact abs_sub_le _ _ _
  rw [integral_add hj (hi v),he]
  rfl

theorem gap_coordinates (n : ℕ) (v : ℝ × ℝ) (t : D.Time) :
    F.gap n v t ≤ F.gap n (|v.1|,0) t + F.gap n (0,|v.2|) t := by
  have hh := F.gap_subadd n (v.1,0) (0,v.2) t
  simp only [Prod.mk_add_mk,zero_add,add_zero,Prod.mk.eta] at hh
  refine hh.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rcases le_total 0 v.1 with h|h
    · rw [abs_of_nonneg h]
    simpa only [abs_of_nonpos h,Prod.neg_mk,neg_zero] using (F.gap_neg n (v.1,0) t).symm
  · rcases le_total 0 v.2 with h|h
    · rw [abs_of_nonneg h]
    simpa only [abs_of_nonpos h,Prod.neg_mk,neg_zero] using (F.gap_neg n (0,v.2) t).symm

theorem gap_small_strip {τ ε : ℝ} (hτ : τ ∈ Ioc 0 D.T) (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ n, (∫ t in Icc τ D.T, F.gap n v t) < ε := by
  have hx : Tendsto (fun v : ℝ × ℝ => |v.1|) (𝓝 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => mem_Ici.mpr (abs_nonneg _)⟩
    simpa using (continuous_fst (X := ℝ) (Y := ℝ)).abs.continuousAt.tendsto (x := 0)
  have hy : Tendsto (fun v : ℝ × ℝ => |v.2|) (𝓝 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => mem_Ici.mpr (abs_nonneg _)⟩
    simpa using (continuous_snd (X := ℝ) (Y := ℝ)).abs.continuousAt.tendsto (x := 0)
  filter_upwards [hx.eventually (F.price_gap_small hτ (half_pos he)),
    hy.eventually (F.factor_gap_small hτ (half_pos he))] with v hv hv' n
  have hi := F.gap_integrable n (|v.1|,0) hτ
  have hj := F.gap_integrable n (0,|v.2|) hτ
  refine (integral_mono_ae (F.gap_integrable n v hτ) (hi.fun_add hj) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact F.gap_coordinates n v ⟨t,hτ.1.trans_le ht.1,ht.2⟩
  rw [integral_add hi hj]
  exact (add_lt_add (hv n) (hv' n)).trans_eq (add_halves _)

end Sequence

end
end LSV.Calibration.CIR
