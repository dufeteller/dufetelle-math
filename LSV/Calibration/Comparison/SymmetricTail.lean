/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.TailIdentity

/-!
# Symmetric pairing of the calibrated tail correction

The tilted tail is decreasing. Exchanging the two integration variables
before taking absolute values saves a factor two for bounded slopes.
Only the reference measure for the slope needs to be atomless.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Calibration.Comparison
noncomputable section

variable {μ : Measure ℝ} [SFinite μ] [NullSingletonClass μ]
  {V G H d : ℝ → ℝ} {L : ℝ}

private def corr (G H d : ℝ → ℝ) (p : ℝ × ℝ) :=
  d p.1 * (((if p.1 < p.2 then (1 : ℝ) else 0) - H p.1) * (G p.2 * d p.2))

private theorem ordered_bound (hH : ∀ x, H x ∈ Icc (0:ℝ) 1) (hm : Antitone H)
    (hG : ∀ x, |G x| ≤ L) (d : ℝ → ℝ) {x z : ℝ} (hx : x < z) :
    |corr G H d (x,z) + corr G H d (z,x)| ≤ L * (|d x| * |d z|) := by
  have he : corr G H d (x,z) + corr G H d (z,x) =
      ((1-H x)*G z - H z*G x)*(d x*d z) := by
    simp only [corr, hx, hx.not_gt, ite_true, ite_false]
    ring
  rw [he, abs_mul, abs_mul (d x)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hH x).2),
    abs_of_nonneg (hH z).1]
  have hl := (abs_nonneg _).trans (hG x)
  nlinarith [mul_le_mul_of_nonneg_left (hG z) (sub_nonneg.mpr (hH x).2),
    mul_le_mul_of_nonneg_left (hG x) (hH z).1, mul_le_mul_of_nonneg_right (hm hx.le) hl]

theorem symmetric_tail_bound (hH : ∀ x, H x ∈ Icc (0:ℝ) 1) (hm : Antitone H)
    (hg : Measurable G) (hG : ∀ x, |G x| ≤ L) (hd : Measurable d) (hi : Integrable d μ) :
    Integrable (fun x => d x * tailCorrection μ G H d x) μ ∧
    2 * |∫ x, d x * tailCorrection μ G H d x ∂μ| ≤ L * (∫ x, |d x| ∂μ)^2 := by
  let f := corr G H d
  have hK := (hi.abs.mul_prod hi.abs).const_mul L
  have hme : Measurable f := by
    have hu : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        measurable_const measurable_const
    exact (hd.comp measurable_fst).mul ((hu.sub (hm.measurable.comp measurable_fst)).mul
      ((hg.comp measurable_snd).mul (hd.comp measurable_snd)))
  have hf : Integrable f (μ.prod μ) := by
    refine hK.mono' hme.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have ha : |(if p.1 < p.2 then (1:ℝ) else 0) - H p.1| ≤ 1 := by
      split <;> rw [abs_le] <;> constructor <;> linarith [(hH p.1).1,(hH p.1).2]
    simp only [Real.norm_eq_abs, f, corr, abs_mul]
    calc
      _ ≤ |d p.1| * (1 * (L * |d p.2|)) := by gcongr; exact hG _
      _ = _ := by ring
  have he (x : ℝ) : (∫ z, f (x,z) ∂μ) = d x * tailCorrection μ G H d x := by
    unfold f corr tailCorrection
    simp only [integral_const_mul]
  have hn : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    simp [ae_iff]
  have ht := integral_mono_of_nonneg (f := fun p => |f p + f p.swap|)
    (ae_of_all _ fun _ => abs_nonneg _) hK (by
      filter_upwards [hn] with p hp
      rcases lt_or_gt_of_ne hp with hx | hx
      · exact ordered_bound hH hm hG d hx
      · rw [add_comm, mul_comm |d p.1|]
        exact ordered_bound hH hm hG d hx)
  have heq : (∫ x, d x * tailCorrection μ G H d x ∂μ) = ∫ p, f p ∂μ.prod μ := by
    rw [integral_prod f hf]
    simp_rw [he]
  refine ⟨hf.integral_prod_left.congr (ae_of_all _ he), ?_⟩
  rw [integral_const_mul, integral_prod_mul (fun x => |d x|) (fun x => |d x|)] at ht
  have hb := norm_integral_le_integral_norm (μ := μ.prod μ) (fun p => f p + f p.swap)
  simp only [Real.norm_eq_abs] at hb
  rw [integral_add hf (show Integrable (fun p => f p.swap) (μ.prod μ) from hf.swap),
    integral_prod_swap, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  rw [heq,pow_two]
  exact hb.trans ht

omit [SFinite μ] in
/-- The improved loss is (L/2) ∫ 1/V dμ when the primitive slope has
absolute value at most L. The two probability measures can have atoms. -/
theorem calibratedTailDifference_symmetric [IsFiniteMeasure μ] {c a : ℝ}
    (hV : HasTailPrimitive μ c G V) (hp : ∀ x, 0 < V x)
    (hg : Measurable G) (hG : ∀ x, |G x| ≤ L)
    (hi : MemLp (fun x => 1 / √(V x)) 2 μ) (ha : 0 ≤ a)
    (p q : Measure ℝ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    Integrable (fun x => signedTail p q x * calibratedTailDifference p q a V x) μ ∧
    a / (∫ z, V z ∂p) * (1 - L / 2 * ∫ z, 1 / V z ∂μ) *
      localizedEnergy μ V (signedTail p q) ≤
      ∫ x, signedTail p q x * calibratedTailDifference p q a V x ∂μ := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hG 0)
  have ig : Integrable G μ :=
    (integrable_const L).mono' hg.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).trans_le (hG x))
  have h₁ := hV.moment_pos ig hp p
  have h₂ := hV.moment_pos ig hp q
  have hn (ν : Measure ℝ) : 0 ≤ᵐ[ν] V := ae_of_all _ fun y => (hp y).le
  have hm : Antitone (tiltedTail q V) := by
    intro x y he
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set (hV.integrable ig q).integrableOn (ae_restrict_of_ae (hn q))
        (Ioi_subset_Ioi he).eventuallySubset) h₂.le
  let D := signedTail p q
  let H := tiltedTail q V
  let s := a / ∫ z, V z ∂p
  have hd := weightedSignedTail_memLp p q (hV.integrable ig μ) (hn μ)
  have ht := weightedTail_product (G := fun _ => 1) (ae_of_all μ hp) hi hd
  simp only [one_mul] at ht
  obtain ⟨hR,hb⟩ := symmetric_tail_bound
    (tiltedTail_mem_Icc (hV.integrable ig q) (hn q) h₂) hm hg hG
    (signedTail_measurable p q) ht.1
  have he (x) : (√(V x) * D x)^2 = V x * D x ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (hp x).le]
  have hE : Integrable (fun x => V x * D x ^ 2) μ :=
    hd.integrable_sq.congr (ae_of_all _ he)
  have hsq : (∫ x, |D x| ∂μ)^2 ≤ (∫ x, 1 / V x ∂μ) * localizedEnergy μ V D := by
    have hu := pow_le_pow_left₀ (integral_nonneg (fun _ => abs_nonneg _)) ht.2 2
    have heq : (fun x => (1 / √(V x)) ^ 2) = fun x => 1 / V x := by
      funext x
      rw [div_pow, one_pow, Real.sq_sqrt (hp x).le]
    have hn' : 0 ≤ localizedEnergy μ V D :=
      integral_nonneg (fun x => mul_nonneg (hp x).le (sq_nonneg _))
    rw [heq, mul_pow, Real.sq_sqrt (integral_nonneg (fun x =>
      div_nonneg zero_le_one (hp x).le)), Real.sq_sqrt hn'] at hu
    exact hu
  have eq : (fun x => signedTail p q x * calibratedTailDifference p q a V x) =
      fun x => s * (V x * D x ^ 2 + D x * tailCorrection μ G H D x) := by
    funext x
    rw [calibratedTailDifference_eq_localizedFlux hV ig h₁ h₂]
    unfold localizedFlux s D H
    ring
  rw [eq]
  refine ⟨(hE.add hR).const_mul s,?_⟩
  rw [integral_const_mul, integral_add hE hR, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ha h₁.le)
  have ha' := hb.trans (mul_le_mul_of_nonneg_left hsq hL)
  unfold localizedEnergy D H at *
  linarith only [ha', (abs_le.mp (show |∫ x, signedTail p q x *
    tailCorrection μ G (tiltedTail q V) (signedTail p q) x ∂μ| ≤ _ from le_rfl)).1]

end
end LSV.Calibration.Comparison
