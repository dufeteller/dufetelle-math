/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.GradientProbe

/-!
# Temporal and spatial oscillations of localized averages
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {f : Field} {K : ℝ} {a : ℝ → ℝ} {t : ℝ}

theorem time_mass (ht : t ∈ time 1) : volume.real (Icc t 0) = -t := by
  rw [Real.volume_real_Icc,zero_sub,max_eq_left (neg_nonneg.mpr ht.2)]

theorem pair_square (hf : Bdd f) {k : ℝ → ℝ} (hc : Continuous k) (hk : ∀ x, |k x| ≤ K)
    (ht : t ∈ time 1) :
    (∫ s in Icc t 0, pair k f s)^2 ≤ (-t)*2*(K^2*energy 1 f) := by
  let S := Icc t 0 ×ˢ space 1
  let G (z : ℝ × ℝ) := k z.2 * f z
  have hs : S ⊆ box 1 := prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl
  have hi : IntegrableOn G S (volume.prod volume) :=
    (hf.integrable_weight (hc.comp continuous_snd) 1).mono_set hs
  have hg : IntegrableOn (fun z => G z^2) S (volume.prod volume) := by
    simp only [G,mul_pow]
    exact (hf.sq.integrable_weight ((hc.comp continuous_snd).pow 2) 1).mono_set hs
  have : IsFiniteMeasure ((volume.prod volume).restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ,Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have he := square_integral_le_mass_mul_square _ G
    ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hg)
  have hv : ((volume.prod volume).restrict S).real univ = -t*2 := by
    rw [Measure.real,Measure.restrict_apply_univ]
    change (volume.prod volume).real (Icc t 0 ×ˢ Icc (-(1:ℝ)) 1) = _
    rw [measureReal_prod_prod,time_mass ht,Real.volume_real_Icc]
    norm_num
  rw [hv,setIntegral_prod G hi] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (neg_nonneg.mpr ht.2) (by norm_num)))
  have hh : (∫ z in S, G z^2) ≤ ∫ z in S, K^2*(f z)^2 := by
    refine integral_mono_ae hg (((hf.sq.on_box 1).mono_set hs).const_mul _) (ae_of_all _ fun z => ?_)
    unfold G
    dsimp only
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hk z.2).trans (le_abs_self K))) (sq_nonneg _)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hf.sq.on_box 1)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hs _)) (sq_nonneg _))

theorem drift_bdd (U : Flow) (ha : Bdd (frozen a)) (b : ℝ) : Bdd (drift U a b) :=
  U.bv.sub (ha.mul (Bdd.const b))

theorem Flow.time_change (U : Flow) (ha : Bdd (frozen a)) (b : ℝ) (P : Probe)
    (hp : ∀ x, |P.p x| ≤ K) (ht : t ∈ time 1) :
    (pair P.k (centered b U.g) 0 - pair P.k (centered b U.g) t)^2 ≤
      (-t)*2*(K^2*energy 1 (drift U a b)) := by
  rw [U.pairing a b P ht]
  exact pair_square (drift_bdd U ha b) P.cp hp ht

theorem pair_integrable (hf : Bdd f) {k : ℝ → ℝ} (hc : Continuous k) :
    IntegrableOn (pair k f) (time 1) := by
  have hi : IntegrableOn (fun z => k z.2 * f z) (time 1 ×ˢ space 1) (volume.prod volume) :=
    hf.integrable_weight (hc.comp continuous_snd) _
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

theorem average_bound {F : ℝ → ℝ} (hi : IntegrableOn F (time 1))
    {c D : ℝ} (h : ∀ t ∈ time 1, (c-F t)^2 ≤ D) :
    (c - ∫ t in time 1, F t)^2 ≤ D := by
  let d := c - ∫ t in time 1, F t
  have hh : volume.real (time 1) = 1 := by rw [time,Real.volume_real_Icc]; norm_num
  have hx : IsFiniteMeasure (volume.restrict (time 1)) := by unfold time; infer_instance
  have he := integral_mono_ae ((integrable_const (2*d*c-d^2)).sub (hi.const_mul (2*d)))
    (integrable_const D) ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      show 2*d*c-d^2-2*d*F t ≤ D by nlinarith [h t ht,sq_nonneg (d-(c-F t))])
  erw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
    setIntegral_const,setIntegral_const,hh,one_smul,one_smul] at he
  unfold d at he
  linarith

theorem Flow.average_change (U : Flow) (ha : Bdd (frozen a)) (b : ℝ) (P : Probe)
    (hk : ∀ x, |P.k x| ≤ K) (hp : ∀ x, |P.p x| ≤ K) :
    (pair P.k (centered b U.g) 0)^2 ≤
      4*K^2*(energy 1 (centered b U.g) + energy 1 (drift U a b)) := by
  have ht : (-1:ℝ) ∈ time 1 := ⟨le_rfl,by norm_num⟩
  have hi := pair_integrable (U.bg.center b) P.ck
  have hd := average_bound hi (c := pair P.k (centered b U.g) 0)
    (D := 2*(K^2*energy 1 (drift U a b))) fun s hs => by
      have hh := U.time_change ha b P hp hs
      have hh' : -s ≤ 1 := by linarith [hs.1]
      rw [mul_assoc] at hh
      exact hh.trans (mul_le_of_le_one_left
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (energy_nonneg _ _))) hh')
  have hw := pair_square (U.bg.center b) P.ck hk ht
  rw [neg_neg,one_mul] at hw
  unfold time at hd
  nlinarith only [hw,hd,sq_nonneg (pair P.k (centered b U.g) 0 -
    2*(∫ s in Icc (-1:ℝ) 0, pair P.k (centered b U.g) s))]

end
end LSV.Calibration.V5.Parabolic
