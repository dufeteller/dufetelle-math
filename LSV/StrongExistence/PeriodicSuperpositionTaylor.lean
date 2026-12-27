/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarAdjointTaylorIntegrated

/-! Second-order consistency for a classical density with two spatial
derivatives. The remainder uses the variation of the Hessian on the
translation segment. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

private theorem integral_one_sub_unit : (∫ u in (0 : ℝ)..1, 1-u) = 1/2 := by
  change (∫ u in (0 : ℝ)..1, (fun _ => 1) u - id u) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable (μ := volume) 0 1),intervalIntegral.integral_const]
  simp only [id_eq]
  rw [integral_id]
  norm_num

/-- The order-two remainder only involves the increment of the Hessian.
This form applies to classical densities having exactly two spatial
derivatives. -/
theorem planarTaylorTranslationRemainder_of_C2
    (f : (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (v x : ℝ × ℝ) :
    planarTaylorTranslationRemainder f v x =
      ∫ u in (0 : ℝ)..1, (1-u) *
        (planarSecondDifferential f (x+u • v) v v - planarSecondDifferential f x v v) := by
  let G (u : ℝ) := planarSecondDifferential f (x+u • v) v v
  have hG : Continuous G := by
    have hc := hf.continuous_iteratedFDeriv (m := 2) le_rfl
    have H := hc.comp (show Continuous (fun u : ℝ => x+u • v) by fun_prop)
    have H' := (continuous_eval_const (fun _ : Fin 2 => v)).comp H
    convert H' using 1
    funext u
    exact (iteratedFDeriv_two_apply (𝕜 := ℝ) (f := f) (x+u • v) (fun _ => v)).symm
  have hi : IntervalIntegrable (fun u : ℝ => (1-u)*G u) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hG).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u : ℝ => (1-u)*G 0) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := v) (n := 1) (fun _ _ => hf.contDiffAt)
  norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply,planarSecondDifferential,smul_eq_mul] at ht
  change _ = ∫ u in (0 : ℝ)..1, (1-u)*(G u-planarSecondDifferential f x v v)
  have he : G 0 = planarSecondDifferential f x v v := by simp [G]
  rw [← he]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const,integral_one_sub_unit]
  have hh : f (x+v) = f x + fderiv ℝ f x v + ∫ u in (0 : ℝ)..1, (1-u)*G u := by
    rw [ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    apply congrArg ((1-u) * ·)
    exact iteratedFDeriv_two_apply (𝕜 := ℝ) (f := f) (x+u • v) (fun _ => v)
  unfold planarTaylorTranslationRemainder
  rw [hh,he]
  ring

/-- A modulus of continuity of the Hessian on the translation segment
bounds the local error by the square of the translation distance. -/
theorem planarTaylorTranslationRemainder_of_C2_le
    (f : (ℝ × ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (v x : ℝ × ℝ) (B : ℝ)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x+u • v) - fderiv ℝ (fderiv ℝ f) x‖ ≤ B) :
    |planarTaylorTranslationRemainder f v x| ≤ B*‖v‖^2/2 := by
  let H := fun z => fderiv ℝ (fderiv ℝ f) z
  let g := fun u : ℝ => (1-u) *
    (planarSecondDifferential f (x+u • v) v v - planarSecondDifferential f x v v)
  have hc : Continuous H :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv (by norm_num)
  have hgc : Continuous g := by
    change Continuous (fun u : ℝ => (1-u) * ((H (x+u • v)) v v - (H x) v v))
    fun_prop
  have hh (u : ℝ) (hu : u ∈ Icc 0 1) : ‖g u‖ ≤ (1-u)*(B*‖v‖^2) := by
    have hu' := sub_nonneg.mpr hu.2
    have h := (ContinuousLinearMap.le_opNorm ((H (x+u • v) - H x) v) v).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm (H (x+u • v) - H x) v).trans
        (mul_le_mul_of_nonneg_right (hB u hu) (norm_nonneg v))) (norm_nonneg v))
    change ‖(1-u) * ((H (x+u • v)) v v - (H x) v v)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hu']
    apply mul_le_mul_of_nonneg_left _ hu'
    simpa only [sub_apply,mul_assoc,pow_two] using h
  have hi : Continuous (fun u : ℝ => (1-u)*(B*‖v‖^2)) := by fun_prop
  rw [planarTaylorTranslationRemainder_of_C2 f hf v x,← Real.norm_eq_abs]
  calc
    ‖∫ u in (0 : ℝ)..1, g u‖ ≤ ∫ u in (0 : ℝ)..1, ‖g u‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ u in (0 : ℝ)..1, (1-u)*(B*‖v‖^2) :=
      intervalIntegral.integral_mono_on (by norm_num) (hgc.norm.intervalIntegrable _ _)
        (hi.intervalIntegrable _ _) hh
    _ = _ := by
      rw [intervalIntegral.integral_mul_const,integral_one_sub_unit]
      ring


theorem continuous_planarAdjointSourceRemainder_of_C2
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ 2 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (r : ℝ) :
    Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planarAdjointSourceRemainder F r w.1 w.2) := by
  have hD1 := continuous_partial_iteratedFDeriv
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) 2 1 hF (by norm_num)
  have hD2 := continuous_partial_iteratedFDeriv
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) 2 2 hF (by norm_num)
  have h1 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 1 (fun x => F x w.2) w.1 (fun _ => w.2)) := by
    fun_prop
  have h2 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 2 (fun x => F x w.2) w.1 (fun _ => w.2)) := by
    fun_prop
  simp only [iteratedFDeriv_one_apply] at h1
  simp only [iteratedFDeriv_two_apply] at h2
  have hshift : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      F (w.1-r • w.2) w.2) := by
    have hm : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        (w.1-r • w.2,w.2)) := by fun_prop
    exact hF.continuous.comp hm
  unfold planarAdjointSourceRemainder planarSecondDifferential
  exact ((hshift.sub hF.continuous).add (continuous_const.mul h1)).sub
    (continuous_const.mul h2)

/-- The order-two remainder has one integrable bound as soon as the
second derivatives have a quadratic-weighted majorant in the innovation. -/
theorem planarAdjointSourceRemainder_integrable_of_C2
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ 2 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (r : ℝ)
    (B : (ℝ × ℝ) → ℝ) (hB : Integrable (fun z => B z*‖z‖^2) volume)
    (hb : ∀ x z, ‖fderiv ℝ (fderiv ℝ (fun y => F y z)) x‖ ≤ B z) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planarAdjointSourceRemainder F r w.1 w.2) (ν.prod volume) := by
  refine ((hB.comp_snd ν).const_mul (r^2)).mono'
    (continuous_planarAdjointSourceRemainder_of_C2 F hF r).aestronglyMeasurable ?_
  refine ae_of_all _ (fun w => ?_)
  let f := fun y => F y w.2
  have hc : ContDiff ℝ 2 f := hF.comp (contDiff_id.prodMk contDiff_const)
  have he (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ f) (w.1+u • (-r • w.2)) - fderiv ℝ (fderiv ℝ f) w.1‖ ≤ 2*B w.2 := by
    have H := norm_sub_le (fderiv ℝ (fderiv ℝ f) (w.1+u • (-r • w.2))) (fderiv ℝ (fderiv ℝ f) w.1)
    exact H.trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))
  have H := planarTaylorTranslationRemainder_of_C2_le f hc (-r • w.2) w.1 (2*B w.2) he
  rw [← planarAdjointSourceRemainder_eq_translation] at H
  rw [norm_smul,norm_neg,Real.norm_eq_abs,mul_pow,sq_abs] at H
  rw [Real.norm_eq_abs]
  exact H.trans_eq (by ring)

/-- Integrated adjoint remainders divided by the time step tend to zero.
The source densities and the Gaussian parameters may vary with the time
cell. Uniform continuity is only needed on spatial compact sets for
each fixed innovation. -/
theorem tendsto_integrated_planar_adjoint_remainder_C2
    {P : Type*} [PseudoMetricSpace P] {K : Set P} (hK : IsCompact K)
    (F : P → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ∀ a ∈ K, ∀ z, ContDiff ℝ 2 (fun x => F a x z))
    (hH : ∀ (z : ℝ × ℝ) (R : ℝ), ContinuousOn
      (fun p : P × (ℝ × ℝ) => fderiv ℝ (fderiv ℝ (fun x => F p.1 x z)) p.2)
      (K ×ˢ Metric.closedBall 0 R))
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (B : (ℝ × ℝ) → ℝ)
    (hB : Integrable (fun z => B z * ‖z‖^2) volume)
    (hHb : ∀ a ∈ K, ∀ x z, ‖fderiv ℝ (fderiv ℝ (fun y => F a y z)) x‖ ≤ B z)
    (a : ℕ → P) (ha : ∀ n, a n ∈ K)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hm : ∀ n, Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planarAdjointSourceRemainder (F (a n)) (r n) w.1 w.2)) :
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
      |planarAdjointSourceRemainder (F (a n)) (r n) w.1 w.2|/(r n)^2 ∂ν.prod volume)
      atTop (𝓝 0) := by
  let G (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
    |planarAdjointSourceRemainder (F (a n)) (r n) p.1 p.2|/(r n)^2
  have hG (n : ℕ) : Measurable (G n) := by
    simpa only [Real.norm_eq_abs] using (hm n).norm.div_const ((r n)^2)
  have estimate (n : ℕ) (x z : ℝ × ℝ) (D : ℝ)
      (hD : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (fun y => F (a n) y z)) (x+u • (-r n • z)) -
          fderiv ℝ (fderiv ℝ (fun y => F (a n) y z)) x‖ ≤ D) :
      G n (x,z) ≤ D*‖z‖^2/2 := by
    have H := planarTaylorTranslationRemainder_of_C2_le _ (hF _ (ha n) z) (-r n • z) x D hD
    rw [← planarAdjointSourceRemainder_eq_translation] at H
    apply (div_le_iff₀ (sq_pos_of_pos (hr n))).2
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (hr n).le,mul_pow] at H
    exact H.trans_eq (by ring)
  have hdom (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      ‖G n p‖ ≤ B p.2 * ‖p.2‖^2 := by
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hh (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) :
        ‖fderiv ℝ (fderiv ℝ (fun y => F (a n) y p.2)) (p.1+u • (-r n • p.2)) -
          fderiv ℝ (fderiv ℝ (fun y => F (a n) y p.2)) p.1‖ ≤ 2*B p.2 := by
      let g := fderiv ℝ (fderiv ℝ (fun y => F (a n) y p.2))
      let y := p.1+u • (-r n • p.2)
      change ‖g y-g p.1‖ ≤ _
      exact (norm_sub_le (g y) (g p.1)).trans
        ((add_le_add (hHb _ (ha n) y p.2) (hHb _ (ha n) p.1 p.2)).trans_eq (by ring))
    exact (estimate n p.1 p.2 (2*B p.2) hh).trans_eq (by ring)
  have hpt (p : (ℝ × ℝ) × (ℝ × ℝ)) : Tendsto (fun n => G n p) atTop (𝓝 0) := by
    let x := p.1
    let z := p.2
    rw [Metric.tendsto_atTop]
    intro ε hε
    let d := ε/(1+‖z‖^2)
    have hd : 0 < d := div_pos hε (by positivity)
    let L := K ×ˢ Metric.closedBall (0 : ℝ × ℝ) (‖x‖+1)
    have hL : IsCompact L := hK.prod (isCompact_closedBall _ _)
    have hu₀ : UniformContinuousOn
        (fun p : P × (ℝ × ℝ) => fderiv ℝ (fderiv ℝ (fun x => F p.1 x z)) p.2) L :=
      hL.uniformContinuousOn_of_continuous (hH z (‖x‖+1))
    have hu := (Metric.uniformContinuousOn_iff (s := L) (f :=
      fun p : P × (ℝ × ℝ) => fderiv ℝ (fderiv ℝ (fun x => F p.1 x z)) p.2)).mp hu₀
    obtain ⟨η,hη,huni⟩ := hu d hd
    have ht : Tendsto (fun n => r n * ‖z‖) atTop (𝓝 (0 : ℝ)) := by simpa using hr₀.mul_const ‖z‖
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (min η 1) (lt_min hη zero_lt_one)
    refine ⟨N,fun n hn => ?_⟩
    have hrz : r n * ‖z‖ < min η 1 := by
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hr n).le (norm_nonneg z))] using hN n hn
    have hD (u : ℝ) (hu' : u ∈ Icc 0 1) :
        ‖fderiv ℝ (fderiv ℝ (fun y => F (a n) y z)) (x+u • (-r n • z)) -
          fderiv ℝ (fderiv ℝ (fun y => F (a n) y z)) x‖ ≤ d := by
      have hv : ‖u • (-r n • z)‖ ≤ r n*‖z‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hu'.1,norm_neg,Real.norm_of_nonneg (hr n).le]
        exact mul_le_of_le_one_left (mul_nonneg (hr n).le (norm_nonneg z)) hu'.2
      have hnear : (a n,x+u • (-r n • z)) ∈ L := by
        refine ⟨ha n,?_⟩
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (norm_add_le _ _).trans (add_le_add_right (hv.trans (hrz.trans_le (min_le_right _ _)).le) _)
      have hbase : (a n,x) ∈ L := by
        refine ⟨ha n,?_⟩
        rw [Metric.mem_closedBall,dist_zero_right]
        linarith
      have hdist : dist (a n,x+u • (-r n • z)) (a n,x) < η := by
        rw [Prod.dist_eq,dist_self,dist_eq_norm,add_sub_cancel_left]
        exact max_lt hη (hv.trans_lt (hrz.trans_le (min_le_left _ _)))
      have h := huni _ hnear _ hbase hdist
      let J := fderiv ℝ (fderiv ℝ (fun y => F (a n) y z))
      have hd' := dist_eq_norm (J (x+u • (-r n • z))) (J x)
      exact (hd' ▸ h).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
    refine (estimate n x z d hD).trans_lt ?_
    have hlog : ‖z‖^2 < 2*(1+‖z‖^2) := by nlinarith [sq_nonneg ‖z‖]
    dsimp [d]
    rw [div_mul_eq_mul_div,div_div]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [mul_lt_mul_of_pos_left hlog hε])
  have hi := tendsto_integral_of_dominated_convergence (μ := ν.prod volume)
    (f := fun _ => (0 : ℝ)) (fun w : (ℝ × ℝ) × (ℝ × ℝ) => B w.2*‖w.2‖^2)
    (fun n => (hG n).aestronglyMeasurable) (hB.comp_snd ν) (fun n => ae_of_all _ (hdom n))
    (ae_of_all _ hpt)
  simpa only [G,integral_zero] using hi


end LSV
