/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceSupport
import LSV.Interval.Diagonal
import LSV.ScalarPathMarginalCurve

/-!
# Two kinds of averaging over price

The average of a controlled continuous function varies continuously
along the paths of the scalar law. In the price part the coefficient is
only Borel in time. It stays at the same time in both terms of each
difference, so it only contributes its uniform bound.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} {d : Model} {F : Parameter ι → ℝ}

theorem Controlled.integrable (H : Controlled F) (ν : ProbabilityMeasure ℝ)
    (s : ℝ) (v : ι → ℝ) :
    Integrable (fun x => F (s,v,x)) (ν : Measure ℝ) := by
  obtain ⟨C,h⟩ := H.bound (isCompact_singleton (x := s)) continuous_id
    (continuous_const (y := v))
  exact Integrable.of_bound (H.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    C (ae_of_all _ (h s rfl))

theorem Controlled.path_average (H : Controlled F)
    {T : ℝ} (hT : 0 ≤ T) (ν : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {τ σ : X → ℝ} (ht : Continuous τ) (hs : Continuous σ) {v : X → ι → ℝ} (hv : Continuous v) :
    Continuous (fun w => ∫ x, F (τ w,v w,x) ∂(scalarPathMarginal T hT ν (σ w) : Measure ℝ)) := by
  have he (w : X) := scalarPathMarginal_integral T hT ν (σ w) (fun x => F (τ w,v w,x))
    (H.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).stronglyMeasurable
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨C,h⟩ := H.bound (isCompact_closedBall w 1) ht hv
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun u => ((H.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.comp
        (ContinuousMap.measurable_eval _)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds w zero_lt_one] with u hu
    exact ae_of_all _ fun _ => h _ hu _
  · exact ae_of_all _ fun z => (H.continuous.comp (ht.prodMk
      (hv.prodMk (z.continuous.comp ((scalarTimeClamp T hT).continuous.comp hs))))).continuousAt

variable (A : Target d) (Q : ℝ → ProbabilityMeasure ℝ)

include A in
theorem Controlled.weighted_integrable (H : Controlled F)
    {a : ℝ} (ha : 0 ≤ a) (hq : Continuous Q)
    {τ : ℝ → ℝ} (ht : Continuous τ) {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => d.priceAverage Q (fun x => F (τ s,v s,x)) s) (Icc a d.T) := by
  obtain ⟨C,h⟩ := H.bound (isCompact_Icc (a := a) (b := d.T)) ht hv
  exact A.priceAverage_integrable hq (g := fun w => F (τ w.1,v w.1,w.2))
    (H.continuous.comp ((ht.comp continuous_fst).prodMk
      ((hv.comp continuous_fst).prodMk continuous_snd))).measurable ha h

include A in
theorem Controlled.weighted_diagonal (H : Controlled F)
    {a : ℝ} (ha : 0 ≤ a)
    {τ : ℝ × ℝ → ℝ} (ht : Continuous τ) {v : ℝ × ℝ → ι → ℝ} (hv : Continuous v) :
    NearDiagonal (fun s u => d.priceAverage Q (fun x => F (τ (s,u),v (s,u),x)) s) a d.T := by
  intro ε hε
  have hA := A.amin_pos.trans_le A.ordered
  have hk : IsCompact (Icc a d.T ×ˢ Icc a d.T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hu⟩ := H.modulus hk ht hv (ε / (A.amax/2)) (by positivity)
  refine ⟨δ,hδ,fun s hs u hw hd => ?_⟩
  have htime : s ∈ Icc 0 d.T := ⟨ha.trans hs.1,hs.2⟩
  have hdiff := hu (s,u) ⟨hs,hw⟩ (s,s) ⟨hs,hs⟩ (by simp [Prod.dist_eq,hd])
  have hb : ∀ᵐ x ∂(Q s : Measure ℝ), ‖d.a (s,x)/2‖ ≤ A.amax/2 := by
    refine ae_of_all _ fun x => ?_
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (A.abs_le s htime x) (by norm_num)
  have hi (r : ℝ) : Integrable
      (fun x => d.a (s,x)/2 * F (τ (s,r),v (s,r),x)) (Q s : Measure ℝ) :=
    (H.integrable _ _ _).bdd_mul
      ((d.ma.comp (measurable_const.prodMk measurable_id)).div_const _).aestronglyMeasurable hb
  have hh := A.priceAverage_bound Q htime (g := fun x => F (τ (s,u),v (s,u),x) -
    F (τ (s,s),v (s,s),x)) hdiff
  rw [mul_div_cancel₀ _ (half_pos hA).ne'] at hh
  unfold Model.priceAverage at *
  rw [← integral_sub (hi u) (hi s),← Real.norm_eq_abs]
  simp_rw [← mul_sub]
  exact hh

end
end LSV.Interval
