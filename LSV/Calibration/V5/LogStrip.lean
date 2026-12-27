/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogSlices

/-!
# Logarithmic primitives and their weighted energy on compact price strips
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


theorem lm_primitive (n : ℕ) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧ ∀ t ∈ Ioc 0 d.T, B.PriceTime t →
      (∀ᵐ x ∂volume, F.lm n (t,x) = G (t,x)) ∧ ∀ a x : ℝ,
      G (t,x) = G (t,a) + ∫ z in a..x, F.ld n (t,z) := by
  obtain ⟨G,hG,h⟩ := LSV.exists_measurable_weak_moment_representative
    _ _ (F.lm_meas n) (F.ld_meas n)
  refine ⟨G,hG,fun t ht hb => ?_⟩
  let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
  let A := (F.A n).atTime s
  let v := (F.J n).θ (s,F.m n t)
  have heq (x : ℝ) : F.atPrice n (t,x) = A.input v x := by
    simp only [atPrice,Stage.Projection.sample,Stage.Projection.parameter,Data.date_of_mem ht]
    rfl
  have hd : SectionDerivative univ (fun x => F.lm n (t,x)) (fun x => F.ld n (t,x)) := by
    have hl := A.log_section (tests φ n) (F.test n) v (F.scale n) (B := B) hb
    have hm (x : ℝ) : F.ld n (t,x) = A.logSlope (tests φ n) v D x := by
      rw [ld,heq]
      exact A.logDer_eq _ _ _ _
    simp_rw [hm,lm,heq]
    exact hl
  obtain ⟨he,hac,hd'⟩ := h t hd.weak
  refine ⟨he,fun a x => ?_⟩
  have hi : (∫ z in a..x, deriv (fun u => G (t,u)) z) = ∫ z in a..x, F.ld n (t,z) :=
    intervalIntegral.integral_congr_ae (hd'.mono fun _ hz _ => hz)
  rw [← hi,(hac a x).integral_deriv_eq_sub,add_sub_cancel]

theorem log_strip (hd : F.FiniteDissipation) {δ r : ℝ} (hr : B.Allows r)
    (hδ : 0 < δ) (K : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, (∫⁻ t in Icc δ d.T, ∫⁻ x in Icc (-K) K,
      ENNReal.ofReal (Y.q.q (t,x)) * ENNReal.ofReal (F.logEnergy r n (t,x))) ≤ C := by
  obtain ⟨M,hM,h⟩ := F.log_slices hd hr hδ
  refine ⟨ENNReal.ofReal (M * F.limitBound),ENNReal.ofReal_ne_top,fun n => ?_⟩
  let G (t : ℝ) := M * F.spend n t
  obtain ⟨hi,hb⟩ := F.total_spend n
  have hg : IntegrableOn G (Ioc 0 d.T) := hi.const_mul M
  have hp (t : ℝ) : 0 ≤ G t := mul_nonneg hM.le ((F.J n).spent_nonneg _ _ _)
  have hu : (∫⁻ t in Ioc 0 d.T, ENNReal.ofReal (G t)) ≤ ENNReal.ofReal (M * F.limitBound) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hp)]
    apply ENNReal.ofReal_le_ofReal
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hM.le
  have hl : volume.restrict (Icc δ d.T) ≤ volume.restrict (Ioc 0 d.T) :=
    Measure.restrict_mono (show Icc δ d.T ⊆ Ioc 0 d.T from fun _ ht => ⟨hδ.trans_le ht.1,ht.2⟩) le_rfl
  refine le_trans ?_ ((lintegral_mono' hl (le_refl (fun t => ENNReal.ofReal (G t)))).trans hu)
  apply lintegral_mono_ae
  filter_upwards [h n,ae_restrict_mem measurableSet_Icc] with t ht ht'
  have hb : (∫⁻ x, ENNReal.ofReal (F.logEnergy r n (t,x)) ∂(Z.Q t : Measure ℝ)) ≤
      ENNReal.ofReal (G t) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ht.1 (ae_of_all _ fun x => F.logEnergy_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal ht.2
  have hm : Measurable (fun x => ENNReal.ofReal (F.logEnergy r n (t,x))) := ((F.logEnergy_meas r n).comp
    ((measurable_const (a := t)).prodMk measurable_id)).ennreal_ofReal
  have hq : Measurable (fun x => ENNReal.ofReal (Y.q.q (t,x))) := (Y.q.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)).ennreal_ofReal
  rw [← Y.q.law t ⟨hδ.trans_le ht'.1,ht'.2⟩,lintegral_withDensity_eq_lintegral_mul _ hq hm] at hb
  exact le_trans (lintegral_mono' Measure.restrict_le_self (le_refl _)) hb

end Sequence
end
end LSV.Calibration.V5
