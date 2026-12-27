/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.IntegralEvolution
import LSV.Interval.Envelope
import LSV.AsymptoticArzelaAscoli

/-!
# Integral equations starting at a singular endpoint

Continuous curves are obtained by compactness of bounded-speed
regularizations. The Lipschitz constants may diverge. There is no
requirement that the limiting field be continuous at the initial time.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [ProperSpace E] {T : ℝ}

omit [CompleteSpace E] in
/-- Compactness of integral curves with a uniform speed bound. Consistency
is only needed along converging subsequences at positive times. -/
theorem compact_evolution (hT : 0 ≤ T) (x : E) (G : ℝ → E → E)
    (u g₀ : ℕ → ℝ → E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n t, ‖g₀ n t‖ ≤ C) (h₀ : ∀ n, u n 0 = x)
    (hint : ∀ n, IntegrableOn (g₀ n) (Icc 0 T))
    (hsol : ∀ n, ∀ t ∈ Icc 0 T, u n t = x + ∫ s in Ioc 0 t, g₀ n s)
    (he : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ t ∈ Ioc 0 T, ∀ z,
      Tendsto (fun n => u (σ n) t) atTop (𝓝 z) →
      Tendsto (fun n => g₀ (σ n) t) atTop (𝓝 (G t z))) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = x ∧ IntegrableOn (fun t => G t (u t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t = x + ∫ s in Ioc 0 t, G s (u s) := by
  have hlo (n : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      dist (u n t) (u n s) ≤ C * (t-s) := by
    rw [dist_eq_norm,hsol n _ ht,hsol n _ hs,add_sub_add_left_eq_sub,
      primitive_increment (hint n) hs ht hst]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc s t) (f := g₀ n) measure_Ioc_lt_top (fun _ _ => hb _ _)
    rwa [volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)] at h
  let Y := Metric.closedBall x (C*T)
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (n : ℕ) (s : Icc (0:ℝ) T) : Y := ⟨u n s,by
    have hh := hlo n (left_mem_Icc.mpr hT) s.property s.property.1
    rw [h₀,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left s.property.2 hC)⟩
  have hm (n : ℕ) (s t : Icc (0:ℝ) T) : dist (f n s) (f n t) ≤ C * dist s t := by
    change dist (u n s) (u n t) ≤ C * dist s.val t.val
    rcases le_total t.val s.val with h|h
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlo n t.property s.property h
    rw [dist_comm,dist_comm s.val,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hlo n s.property t.property h
  obtain ⟨v,σ,hσ,hv⟩ := LSV.asymptotic_arzela_ascoli f (by
    intro ε hε
    refine ⟨ε/(C+1),by positivity,0,fun n _ s t hst => (hm n s t).trans ?_⟩
    linarith [(lt_div_iff₀ (by positivity : 0 < C+1)).mp hst,dist_nonneg (x := s) (y := t)])
  let w (s : ℝ) : E := v (projIcc 0 T hT s)
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun n => u (σ n) s) atTop (𝓝 (w s)) := by
    unfold w
    rw [projIcc_of_mem hT hs]
    exact continuous_subtype_val.continuousAt.tendsto.comp (hv.tendsto_at ⟨s,hs⟩)
  let g (n : ℕ) := g₀ (σ n)
  have htend (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Tendsto (fun n => g n s) atTop (𝓝 (G s (w s))) :=
    he σ hσ s hs _ (hw _ (Ioc_subset_Icc_self hs))
  have hx : w 0 = x := tendsto_nhds_unique (hw 0 (left_mem_Icc.mpr hT))
    (by simp_rw [h₀]; exact tendsto_const_nhds)
  refine ⟨w,continuous_subtype_val.comp (v.continuous.comp continuous_projIcc),hx,?_,?_⟩
  · unfold IntegrableOn
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := T))]
    have hl' := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))).mono htend
    have hme (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Ioc 0 T)) :=
      ((hint (σ n)).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hme hl') C
      (hl'.mono fun s hs => le_of_tendsto hs.norm (Eventually.of_forall fun _ => hb _ _))
  · intro t ht
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
    have hlim : Tendsto (fun n => ∫ s in Ioc 0 t, g n s) atTop (𝓝 (∫ s in Ioc 0 t, G s (w s))) :=
      tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => ((hint (σ n)).mono_set hsub).aestronglyMeasurable)
        (integrable_const _) (fun _ => ae_of_all _ fun _ => hb _ _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => htend s ⟨hs.1,hs.2.trans ht.2⟩)
    exact tendsto_nhds_unique (hw t ht) ((hlim.const_add x).congr'
      (Eventually.of_forall fun n => (hsol (σ n) t ht).symm))

theorem evolution_limit (hT : 0 ≤ T) (x : E) (F : ℕ → ℝ → E → E) (G : ℝ → E → E)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n t v, ‖F n t v‖ ≤ C)
    (hi : ∀ n, ∀ u : ℝ → E, Continuous u →
      IntegrableOn (fun t => F n t (u t)) (Icc 0 T))
    (hl : ∀ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ t v w, ‖F n t v - F n t w‖ ≤ K * ‖v-w‖)
    (he : ∀ t ∈ Ioc 0 T, Continuous (G t) ∧ ∀ᶠ n in atTop, F n t = G t) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = x ∧ IntegrableOn (fun t => G t (u t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t = x + ∫ s in Ioc 0 t, G s (u s) := by
  choose K hk hL using hl
  choose u hu h₀ hint hsol using fun n =>
    integral_evolution hT (F n) x (hi n) (hk n) (fun s _ => hL n s)
  refine compact_evolution hT x G u (fun n s => F n s (u n s)) hC
    (fun n s => hb n s _) h₀ hint hsol ?_
  intro σ hσ s hs z hz
  apply (((he s hs).1.tendsto z).comp hz).congr'
  filter_upwards [hσ.tendsto_atTop.eventually (he s hs).2] with n hn
  exact congrFun hn.symm _

end
end LSV.Interval.Direct
