/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierMode
import Foundations.Analysis.HilbertModeContinuity

/-! From square-integrable modal forcing to a continuous Hilbert curve. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

/-- The damped modal solutions with a summable weighted source budget
reconstruct a continuous Hilbert curve of zero trace. The same budget
controls the squared norm at each time and the integral of the weighted
squares of its coefficients. -/
theorem exists_forcedFourier_reconstruction {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (rate : ι → ℂ) (f : ι → ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ i, (rate i).re < 0)
    (hf : ∀ i, IntervalIntegrable (f i) volume 0 T)
    (hf₂ : ∀ i, IntervalIntegrable (fun s => ‖f i s‖ ^ 2) volume 0 T)
    (hB : Summable (fun i => (-(rate i).re)⁻¹ * ∫ s in 0..T, ‖f i s‖ ^ 2)) :
    let A (i : ι) := -(rate i).re
    let B (i : ι) := (A i)⁻¹ * ∫ s in 0..T, ‖f i s‖ ^ 2
    ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      (∀ t ∈ Icc 0 T, (∀ i, ⟪b i, U t⟫_ℂ = forcedFourierMode (rate i) (f i) t) ∧
        ‖U t‖ ^ 2 ≤ ∑' i, B i) ∧
      (∫⁻ s in Ioc 0 T, ∑' i, ENNReal.ofReal (A i * ‖⟪b i, U s⟫_ℂ‖ ^ 2)) ≤
        ENNReal.ofReal (∑' i, B i) := by
  intro A B
  let u := fun i => forcedFourierMode (rate i) (f i)
  have hA (i : ι) : 0 < A i := neg_pos.mpr (hr i)
  have hBn (i : ι) : 0 ≤ B i := mul_nonneg (inv_nonneg.mpr (hA i).le)
    (intervalIntegral.integral_nonneg_of_forall hT (fun s => sq_nonneg ‖f i s‖))
  have he (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖u i t‖ ^ 2 + A i * (∫ s in 0..t, ‖u i s‖ ^ 2) ≤ B i := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    refine (damped_forcedFourierMode_energy (rate i) (f i) ht.1 (hr i)
      ((hf i).mono_set hsub) ((hf₂ i).mono_set hsub)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hA i).le)
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ (fun s => sq_nonneg ‖f i s‖)) (hf₂ i)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : ‖u i t‖ ^ 2 ≤ B i :=
    (le_add_of_nonneg_right (mul_nonneg (hA i).le
      (intervalIntegral.integral_nonneg_of_forall ht.1 (fun s => sq_nonneg ‖u i s‖)))).trans
      (he i t ht)
  have cu (i : ι) : ContinuousOn (u i) (Icc 0 T) :=
    (forcedFourierMode_evolution (rate i) (f i) hT (hf i)).2.1
  obtain ⟨U,cU,hm⟩ := LSV.continuousOn_hilbert_of_modes b (Icc 0 T) u B hB cu hb
  have hzero : U 0 = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr (U 0) i = b.repr 0 i
    rw [b.repr_apply_apply, b.repr_apply_apply, hm 0 ⟨le_rfl, hT⟩ i, inner_zero_right]
    exact (forcedFourierMode_evolution (rate i) (f i) hT (hf i)).1
  refine ⟨U,cU,hzero,?_,?_⟩
  · intro t ht
    refine ⟨hm t ht,?_⟩
    have hp := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (b.repr (U t))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map, b.repr_apply_apply, hm t ht] at hp
    rw [hp]
    exact ((hB.of_nonneg_of_le (fun i => sq_nonneg ‖u i t‖) (hb t ht)).tsum_le_tsum (hb t ht) hB)
  · let Q (i : ι) (s : ℝ) := A i * ‖u i s‖ ^ 2
    let μ := volume.restrict (Ioc (0 : ℝ) T)
    have eq (s : ℝ) (hs : s ∈ Ioc 0 T) (i : ι) :
        ENNReal.ofReal (A i * ‖⟪b i, U s⟫_ℂ‖ ^ 2) = ENNReal.ofReal (Q i s) := by
      rw [hm s (Ioc_subset_Icc_self hs) i]
    have hrw : (∫⁻ s, ∑' i, ENNReal.ofReal (A i * ‖⟪b i, U s⟫_ℂ‖ ^ 2) ∂μ) =
        ∫⁻ s, ∑' i, ENNReal.ofReal (Q i s) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc]
        with s hs
      exact tsum_congr (eq s hs)
    change (∫⁻ s, ∑' i, ENNReal.ofReal (A i * ‖⟪b i, U s⟫_ℂ‖ ^ 2) ∂μ) ≤ _
    rw [hrw]
    have cQ (i : ι) : ContinuousOn (Q i) (Icc 0 T) :=
      continuousOn_const.mul ((cu i).norm.pow 2)
    have iQ (i : ι) : Integrable (Q i) μ := by
      change IntegrableOn (Q i) (Ioc 0 T) volume
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le hT]
      exact cQ i
    rw [lintegral_tsum (fun i => (iQ i).aemeasurable.ennreal_ofReal)]
    have nu (i : ι) (s : ℝ) : 0 ≤ Q i s := mul_nonneg (hA i).le (sq_nonneg _)
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (iQ _) (ae_of_all _ (nu _))]
    calc
      _ ≤ ∑' i, ENNReal.ofReal (B i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply ENNReal.ofReal_le_ofReal
        change (∫ s in Ioc 0 T, Q i s) ≤ B i
        rw [← intervalIntegral.integral_of_le hT]
        simp only [Q, intervalIntegral.integral_const_mul]
        exact (le_add_of_nonneg_left (sq_nonneg ‖u i T‖)).trans (he i T ⟨hT, le_rfl⟩)
      _ = ENNReal.ofReal (∑' i, B i) := ENNReal.ofReal_tsum_of_nonneg hBn hB |>.symm

end DufetelleMath.Analysis
