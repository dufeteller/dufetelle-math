/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarTests

/-!
# A single liminf controls every scalar test on almost all slices
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

variable {p s : ℝ}


open LSV.Interval

def mesh (n : ℕ) := 1/((n:ℝ)+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def limitCost (a : Field) (Q : ℝ → ProbabilityMeasure ℝ) (p t : ℝ) :=
  liminf (fun n => momentCost a Q p (mesh n) t) atTop

theorem limitCost_measurable (ha : Measurable a) (hQ : Continuous Q) (p : ℝ) :
    Measurable (limitCost a Q p) :=
  Measurable.liminf (fun n => measurable_momentCost ha hQ p (mesh n))

theorem Elliptic.uniform_fatou (A : Elliptic a T) (hT : 0 < T) (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : Field} (H : Elliptic a T), A.SameBounds H →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ τ > 0, 2*τ ≤ T →
      (∫⁻ t in Ioc τ (2*τ), limitCost a Q p t) ≤ ENNReal.ofReal (K*τ^(1-p/2)) := by
  obtain ⟨K,hK,h⟩ := A.uniform_mixed_score hT hp
  refine ⟨K,hK,?_⟩
  intro a H heq Q hQ τ hτ ht
  obtain ⟨e,he,h'⟩ := h H heq hQ τ hτ ht
  refine (lintegral_liminf_le (μ := volume.restrict (Ioc τ (2*τ))) (u := atTop)
    (fun n => (measurable_momentCost H.measurable hQ.1 p (mesh n)))).trans ?_
  exact liminf_le_of_frequently_le' ((mesh_limit.eventually (gt_mem_nhds he)).mono
    fun n hn => h' _ ⟨mesh_pos n,hn.le⟩).frequently

theorem Elliptic.fatou (H : Elliptic a T) (hT : 0 < T) (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation a T Q →
      ∀ τ > 0, 2*τ ≤ T →
      (∫⁻ t in Ioc τ (2*τ), limitCost a Q p t) ≤ ENNReal.ofReal (K*τ^(1-p/2)) := by
  obtain ⟨K,hK,h⟩ := H.uniform_fatou hT hp
  exact ⟨K,hK,h H H.same⟩

theorem slope_test_limit (Q : ℝ → ProbabilityMeasure ℝ) (t : ℝ) (f : lineTests) :
    Tendsto (fun n => |∫ y, slope Q (mesh n) (t,y) * f.val y|) atTop
      (𝓝 |∫ y, LineTest.diff f y ∂(Q t : Measure ℝ)|) := by
  obtain ⟨C,_,hC⟩ := scalar_test_error Q t f
  have ht : Tendsto (fun n => ∫ y, density Q (mesh n) (t,y)*LineTest.diff f y) atTop
      (𝓝 (∫ y, LineTest.diff f y ∂(Q t : Measure ℝ))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (show Tendsto (fun n => C*mesh n) atTop (𝓝 0) by
        simpa using mesh_limit.const_mul C))
    rw [Real.dist_eq]
    exact hC _ (mesh_pos n)
  refine ht.abs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [slope_parts Q t (mesh_pos n),abs_neg]

theorem Elliptic.limit_bound (H : Elliptic a T) (hQ : PriceEquation a T Q)
    (hp : p.HolderConjugate s) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (he : limitCost a Q p t ≠ ∞) :
    ScoreBound (Q t) p s (limitCost a Q p t).toReal := by
  let q (y : ℝ) := scalarParametrixInitialMixture a (Q 0) (t,y)
  let E (n : ℕ) := momentCost a Q p (mesh n) t
  have h := (H.score_density hQ).signedParametrixMixture H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip
  have hh := (H.kernel (ht.1.le.trans ht.2)).initialMixture H.measurable Q h
  have hq : SliceLaw (Q t) q := ⟨hh.1.comp (measurable_const.prodMk measurable_id),
    hh.2.1 _ ht,(h _ ht).2.2.2⟩
  obtain ⟨σ,hσ,hσ'⟩ := exists_seq_tendsto_liminf (f := atTop) (u := E)
  have hc : Tendsto (E ∘ σ) atTop (𝓝 (limitCost a Q p t)) := hσ
  have he' : ∀ᶠ n in atTop, E (σ n) ≠ ∞ :=
    (hc.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr he))).mono (fun _ hn => hn.ne)
  intro f
  have hf : MemLp f.val (ENNReal.ofReal s) (volume.withDensity (fun y => ENNReal.ofReal (q y))) :=
    by rw [hq.law]; exact LineTest.mem _ _ f
  have hp' := ((ENNReal.tendsto_toReal he).comp hc).rpow_const
    (p := 1/p) (Or.inr (one_div_nonneg.mpr hp.nonneg))
  refine le_of_tendsto_of_tendsto ((slope_test_limit Q t f).comp hσ')
    (hp'.mul_const ((∫ y, |f.val y|^s ∂(Q t : Measure ℝ))^(1/s))) ?_
  filter_upwards [he'] with n hn
  have hg : Measurable (fun y => slope Q (mesh (σ n)) (t,y)) :=
    (plain_continuous hQ.1 (contDiff_infty_iff_deriv.mp (scalarScaledBump_smooth _)).2
      (bump_compact (mesh_pos _)).deriv).measurable.comp (measurable_const.prodMk measurable_id)
  rw [hq.integral (fun y => |f.val y|^s)]
  exact weighted_holder hp hq.meas hq.pos hg hf hn

end
end LSV.Calibration.V5
