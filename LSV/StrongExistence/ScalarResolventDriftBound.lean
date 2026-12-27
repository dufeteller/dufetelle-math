/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarResolventEnergyEstimate
import LSV.ScalarResolventGronwall

/-! Spatial coercivity for the scalar Fokker–Planck equation with a bounded
Borel drift, in the same resolvent energy as the calibrated scalar price. -/

open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

namespace LSV

/-- A bounded drift correction pairs with the resolvent gradient. Its
cost can be absorbed in any positive part of the density dissipation. -/
theorem scalarResolvent_drift_form_bound (μ ν : ProbabilityMeasure ℝ)
    (w c : ℝ → ℝ) (hw : MemLp w 2 volume) (hc : Measurable c)
    {ε C : ℝ} (hε : 0 < ε) (hbound : ∀ x, |c x| ≤ C) :
    let g := fun x => scalarResolventPotentialGradient μ x - scalarResolventPotentialGradient ν x
    Integrable (fun x => c x * w x * g x) ∧
      (∫ x, c x * w x * g x) ≤
        ε * (∫ x, w x ^ 2) + (C ^ 2 / ε) * scalarResolventEnergy μ ν := by
  intro g
  have hg : MemLp g 2 volume :=
    (scalarResolventPotentialGradient_memLp_two μ).sub (scalarResolventPotentialGradient_memLp_two ν)
  have hcW : MemLp (fun x => c x * w x) 2 volume := by
    apply hw.of_le_mul (hc.aestronglyMeasurable.mul hw.aestronglyMeasurable) (c := C)
    exact ae_of_all _ (fun x => by
      change ‖c x * w x‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (c x)]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have hi : Integrable (fun x => c x * w x * g x) := hcW.integrable_mul hg
  have hwi : Integrable (fun x => w x ^ 2) := hw.integrable_sq
  have ⟨hgi,hgE⟩ := scalarResolventEnergy_controls_gradient μ ν
  have hpoint (x : ℝ) : c x * w x * g x ≤ ε * w x ^ 2 + (C ^ 2 / (4 * ε)) * g x ^ 2 := by
    have habs : c x * w x * g x ≤ C * |w x| * |g x| := by
      calc
        _ ≤ |c x * w x * g x| := le_abs_self _
        _ = |c x| * |w x| * |g x| := by rw [abs_mul, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)) (abs_nonneg _)
    apply habs.trans
    have hd : 0 < 4 * ε := by positivity
    have hSq : 0 ≤ (2 * ε)^2 * w x ^ 2 + C ^ 2 * g x ^ 2 -
        2 * (2 * ε * |w x|) * (C * |g x|) := by
      calc
        0 ≤ (2 * ε * |w x| - C * |g x|)^2 := sq_nonneg _
        _ = _ := by simp only [sub_sq, mul_pow, sq_abs]; ring
    apply (le_of_mul_le_mul_right ?_ hd)
    rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
    linarith only [hSq]
  refine ⟨hi,?_⟩
  have hI := integral_mono hi ((hwi.const_mul ε).add (hgi.const_mul (C ^ 2 / (4 * ε)))) hpoint
  change (∫ x, c x * w x * g x) ≤ ∫ x, ε * w x ^ 2 + (C ^ 2 / (4 * ε)) * g x ^ 2 at hI
  rw [integral_add (hwi.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul] at hI
  refine hI.trans ?_
  have hd : 4 * ε ≠ 0 := by positivity
  calc
    _ ≤ ε * (∫ x, w x ^ 2) + (C ^ 2 / (4 * ε)) * (4 * scalarResolventEnergy μ ν) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hgE
        (by positivity : 0 ≤ C ^ 2 / (4 * ε)))
    _ = _ := by field_simp

/-- The spatial energy budget for variance (a) and drift (b). The
second term changes the reference drift from (-a/2) to (b). -/
theorem scalarResolvent_generator_form_with_drift (μ ν : ProbabilityMeasure ℝ)
    (w a b : ℝ → ℝ) (hw : MemLp w 2 volume) (ha : Measurable a) (hb : Measurable b)
    {amin amax B : ℝ} (hmin : 0 < amin)
    (haBounds : ∀ x, amin ≤ a x ∧ a x ≤ amax) (hbBounds : ∀ x, |b x| ≤ B) :
    let v := fun x => scalarResolventTransportPotential μ x - scalarResolventTransportPotential ν x
    let g := fun x => scalarResolventPotentialGradient μ x - scalarResolventPotentialGradient ν x
    let G := fun x => a x * w x * (v x - w x) + (2 * b x + a x) * w x * g x
    Integrable G ∧
      (∫ x, G x) ≤
        (5 * amax + (2 * B + amax)^2 / (amin / 2)) * scalarResolventEnergy μ ν := by
  intro v g G
  have hcb (x : ℝ) : |2 * b x + a x| ≤ 2 * B + amax := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hmin.le.trans (haBounds x).1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbBounds x) (by norm_num)) (haBounds x).2
  obtain ⟨hA,hAe⟩ := scalarResolvent_generator_form_bound μ ν w a hw ha
    amin amax hmin.le haBounds
  obtain ⟨hD,hDe⟩ := scalarResolvent_drift_form_bound μ ν w (fun x => 2 * b x + a x)
    hw ((measurable_const.mul hb).add ha) (half_pos hmin) hcb
  refine ⟨hA.add hD,?_⟩
  dsimp only [G, v, g]
  rw [integral_add hA hD]
  linarith only [hAe,hDe]

/-- Equal initial laws force equal scalar marginals once the tested
Fokker–Planck equation has supplied the resolvent energy evolution for
the bounded drift. It is the same Gronwall step for both factor profiles. -/
theorem scalarResolvent_laws_equal_of_drift_energy_evolution
    (q r : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hr : Continuous r)
    (a b w : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    {T amin amax B : ℝ} (hmin : 0 < amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (hW : ∀ᵐ t ∂volume.restrict (Ioc 0 T), MemLp (fun x => w (t,x)) 2 volume)
    (hzero : q 0 = r 0) :
    let G := fun t => ∫ x, a (t,x) * w (t,x) *
      (scalarResolventTransportPotential (q t) x - scalarResolventTransportPotential (r t) x - w (t,x)) +
      (2 * b (t,x) + a (t,x)) * w (t,x) *
        (scalarResolventPotentialGradient (q t) x - scalarResolventPotentialGradient (r t) x)
    IntegrableOn G (Ioc 0 T) →
    (∀ t ∈ Icc 0 T, scalarResolventEnergy (q t) (r t) - scalarResolventEnergy (q 0) (r 0)
      = ∫ s in 0..t, G s) →
    ∀ t ∈ Icc 0 T, q t = r t := by
  intro G hG hEq
  let C := 5 * amax + (2 * B + amax)^2 / (amin / 2)
  let E := fun t => scalarResolventEnergy (q t) (r t)
  have he : Continuous E := scalarResolventEnergy_continuous.comp (hq.prodMk hr)
  have hEst : ∀ᵐ t ∂volume.restrict (Ioc 0 T), G t ≤ C * E t := by
    filter_upwards [hW,ae_restrict_mem measurableSet_Ioc] with t hw ht
    have hab := hAB t (Ioc_subset_Icc_self ht)
    exact (scalarResolvent_generator_form_with_drift (q t) (r t) (fun x => w (t,x))
      (fun x => a (t,x)) (fun x => b (t,x)) hw
      (ha.comp (measurable_const.prodMk measurable_id)) (hb.comp (measurable_const.prodMk measurable_id))
      hmin (fun x => (hab x).1) (fun x => (hab x).2)).2
  apply scalarResolvent_laws_equal_of_integrated_energy_bound q r hq hr T C hzero
  intro t ht
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  have hGt : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hG.mono_set hsub)
  have hEt : IntervalIntegrable (fun s => C * E s) volume 0 t := (he.intervalIntegrable _ _).const_mul C
  have hle : (∫ s in 0..t, G s) ≤ ∫ s in 0..t, C * E s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_mono_ae hGt.1 hEt.1 (ae_restrict_of_ae_restrict_of_subset hsub hEst)
  rw [← hEq t ht, intervalIntegral.integral_const_mul] at hle
  linarith only [hle]

end LSV
