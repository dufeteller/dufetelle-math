/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local coercivity of the calibrated tail flux

This is the deterministic integral estimate in the local comparison argument
of *LSV Variance générale*, pp. 53–54. Take `μ = volume.restrict (Set.Icc l u)`,
`G = V'`, and `s = a / m₁`. The real function `d` is a signed tail difference,
and `H` is the normalized reference tail. The proof uses only the range of
`H` and works for any s-finite Borel measure on the real line.

The mixed estimate reserves a positive multiple of both quadratic energies
whenever the localization loss is less than one minus the squared correlation
bound. The identification of the flux from the two laws and the weak energy
identity are separate analytical steps.

The local conversion of Hölder's inequality to square-root notation follows
Romain Dufetelle's `LSV.real_L2_integral_product_bound` in DufetelleMath 2.4.0
(https://doi.org/10.5281/zenodo.25682936).
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LSV.Calibration.Comparison

noncomputable section

/-- The weighted square of the signed tail difference. -/
def localizedEnergy (μ : Measure ℝ) (V d : ℝ → ℝ) : ℝ :=
  ∫ x, V x * d x ^ 2 ∂μ

/-- The product of the two local weighted L² norms. -/
def localizationLoss (μ : Measure ℝ) (V G : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x, (1 / Real.sqrt (V x)) ^ 2 ∂μ) *
    Real.sqrt (∫ x, (G x / Real.sqrt (V x)) ^ 2 ∂μ)

/-- Correction from the numerator tail and the common denominator. -/
def tailCorrection (μ : Measure ℝ) (G H d : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, ((if x < z then (1 : ℝ) else 0) - H x) * (G z * d z) ∂μ

/-- The full localized operator, including the positive calibration scale. -/
def localizedFlux (μ : Measure ℝ) (s : ℝ) (V G H d : ℝ → ℝ) (x : ℝ) : ℝ :=
  s * (V x * d x + tailCorrection μ G H d x)

variable {μ : Measure ℝ} {V G H d : ℝ → ℝ}

private theorem abs_integral_bound {f g : ℝ → ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans (integral_mono_of_nonneg ?_ hg ?_)
  · exact ae_of_all _ (fun x => norm_nonneg (f x))
  · filter_upwards [h] with x hx
    exact (Real.norm_eq_abs _).trans_le hx

private theorem abs_product_L2 {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x * g x| ∂μ) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_mul, Real.sqrt_eq_rpow] using h

private theorem weighted_sq_eq (hV : ∀ᵐ x ∂μ, 0 < V x) (d : ℝ → ℝ) :
    (fun x => (Real.sqrt (V x) * d x) ^ 2) =ᵐ[μ] (fun x => V x * d x ^ 2) := by
  filter_upwards [hV] with x hx
  rw [mul_pow, Real.sq_sqrt hx.le]

/-- A weighted Cauchy–Schwarz bound. With `G = V'` this also controls
the absolute moment difference after integration of the tails. -/
theorem weightedTail_product (hV : ∀ᵐ x ∂μ, 0 < V x)
    (hG : MemLp (fun x => G x / Real.sqrt (V x)) 2 μ)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ) :
    Integrable (fun x => G x * d x) μ ∧
    (∫ x, |G x * d x| ∂μ) ≤
      Real.sqrt (∫ x, (G x / Real.sqrt (V x)) ^ 2 ∂μ) *
        Real.sqrt (localizedEnergy μ V d) := by
  have he : (fun x => G x / Real.sqrt (V x) * (Real.sqrt (V x) * d x)) =ᵐ[μ]
      (fun x => G x * d x) := by
    filter_upwards [hV] with x hx
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne']
  refine ⟨(hG.integrable_mul hd).congr he, ?_⟩
  have h := abs_product_L2 hG hd
  rw [integral_congr_ae (weighted_sq_eq hV d)] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  exact he.symm.mono (fun _ hx => congrArg abs hx)

/-- The integral defining the correction exists for every threshold. -/
theorem tailCorrection_inner_integrable (H : ℝ → ℝ) (x : ℝ)
    (hGd : Integrable (fun z => G z * d z) μ) :
    Integrable (fun z => ((if x < z then (1 : ℝ) else 0) - H x) * (G z * d z)) μ := by
  refine ((hGd.indicator (measurableSet_Ioi (a := x))).sub (hGd.const_mul (H x))).congr ?_
  apply ae_of_all
  intro z
  simp only [Pi.sub_apply, Set.indicator, Set.mem_Ioi, sub_mul, ite_mul, one_mul, zero_mul]

/-- The absolute kernel bound holds without a sign condition on the slope. -/
theorem tailCorrection_abs_le (μ : Measure ℝ) (G H d : ℝ → ℝ)
    (hGd : Integrable (fun z => G z * d z) μ) {x : ℝ} (hx : H x ∈ Set.Icc (0 : ℝ) 1) :
    |tailCorrection μ G H d x| ≤ ∫ z, |G z * d z| ∂μ := by
  apply abs_integral_bound hGd.abs
  apply ae_of_all
  intro z
  have hk : |(if x < z then (1 : ℝ) else 0) - H x| ≤ 1 := by
    rcases hx with ⟨h0, h1⟩
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hk

private theorem weighted_square_bound [IsFiniteMeasure μ] {c L : ℝ} (hc : 0 < c)
    (hV : ∀ᵐ x ∂μ, c ≤ V x) (hG : ∀ᵐ x ∂μ, |G x| ≤ L) :
    (∫ x, (G x / Real.sqrt (V x)) ^ 2 ∂μ) ≤ L ^ 2 * (μ.real Set.univ / c) := by
  calc
    _ ≤ ∫ _ : ℝ, L ^ 2 / c ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
        (integrable_const _) ?_
      filter_upwards [hV, hG] with x hx hg
      rw [div_pow, Real.sq_sqrt (hc.le.trans hx)]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hc hx).trans
        (div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2) hc.le)
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      ring

/-- On a factor interval of length `u - l`, the localization loss is at most
the length times an upper bound on the absolute slope divided by a positive
lower bound on the profile. Thus the mixed coercivity condition can be
enforced by shortening the interval. -/
theorem localizationLoss_Icc_le {l u c L : ℝ} (hlu : l ≤ u) (hc : 0 < c) (hL : 0 ≤ L)
    (hV : ∀ᵐ x ∂volume.restrict (Set.Icc l u), c ≤ V x)
    (hG : ∀ᵐ x ∂volume.restrict (Set.Icc l u), |G x| ≤ L) :
    localizationLoss (volume.restrict (Set.Icc l u)) V G ≤ L * (u - l) / c := by
  have ha := weighted_square_bound (G := fun _ => 1) (L := 1) hc hV
    (ae_of_all _ (fun _ => (abs_one : |(1 : ℝ)| = 1).le))
  have hb := weighted_square_bound hc hV hG
  rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hlu)] at ha hb
  rw [one_pow, one_mul] at ha
  have hw : 0 ≤ (u - l) / c := div_nonneg (sub_nonneg.mpr hlu) hc.le
  unfold localizationLoss
  refine (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL, mul_left_comm, Real.mul_self_sqrt hw,
    mul_div_assoc]

variable [SFinite μ]

private theorem tailCorrection_measurable (hG : Measurable G) (hH : Measurable H)
    (hd : Measurable d) : Measurable (tailCorrection μ G H d) := by
  have hm : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const
  have h := (hm.sub (hH.comp measurable_fst)).mul ((hG.mul hd).comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Integrability and the precise loss in the off-diagonal part of the pairing. -/
theorem tailCorrection_pairing (hV : ∀ᵐ x ∂μ, 0 < V x)
    (hGm : Measurable G) (hHm : Measurable H) (hdm : Measurable d)
    (hH : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hi : MemLp (fun x => 1 / Real.sqrt (V x)) 2 μ)
    (hG : MemLp (fun x => G x / Real.sqrt (V x)) 2 μ)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ) :
    Integrable (fun x => d x * tailCorrection μ G H d x) μ ∧
    |∫ x, d x * tailCorrection μ G H d x ∂μ| ≤
      localizationLoss μ V G * localizedEnergy μ V d := by
  obtain ⟨hGd, hGbound⟩ := weightedTail_product hV hG hd
  have hOne := weightedTail_product (G := fun _ => 1) hV hi hd
  simp only [one_mul] at hOne
  obtain ⟨hdInt, hdbound⟩ := hOne
  have hdom : ∀ᵐ x ∂μ, |d x * tailCorrection μ G H d x| ≤
      |d x| * (∫ z, |G z * d z| ∂μ) := by
    filter_upwards [hH] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (tailCorrection_abs_le μ G H d hGd hx) (abs_nonneg _)
  have hiDom := hdInt.abs.mul_const (∫ z, |G z * d z| ∂μ)
  refine ⟨hiDom.mono' (hdm.mul (tailCorrection_measurable hGm hHm hdm)).aestronglyMeasurable ?_,
    (abs_integral_bound hiDom hdom).trans ?_⟩
  · simpa only [Real.norm_eq_abs] using hdom
  · rw [integral_mul_const]
    have hE : 0 ≤ localizedEnergy μ V d := by
      unfold localizedEnergy
      rw [← integral_congr_ae (weighted_sq_eq hV d)]
      exact integral_nonneg (fun _ => sq_nonneg _)
    refine (mul_le_mul hdbound hGbound (integral_nonneg (fun _ => abs_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_
    unfold localizationLoss
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hE]

/-- Coercivity for the localized integral flux. The conclusion also checks
that the pairing in the Bochner integral is integrable. -/
theorem localizedFlux_coercivity {s : ℝ} (hs : 0 ≤ s)
    (hV : ∀ᵐ x ∂μ, 0 < V x)
    (hGm : Measurable G) (hHm : Measurable H) (hdm : Measurable d)
    (hH : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hi : MemLp (fun x => 1 / Real.sqrt (V x)) 2 μ)
    (hG : MemLp (fun x => G x / Real.sqrt (V x)) 2 μ)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ) :
    Integrable (fun x => d x * localizedFlux μ s V G H d x) μ ∧
    s * (1 - localizationLoss μ V G) * localizedEnergy μ V d ≤
      ∫ x, d x * localizedFlux μ s V G H d x ∂μ := by
  obtain ⟨hR, hbound⟩ := tailCorrection_pairing hV hGm hHm hdm hH hi hG hd
  have hE := hd.integrable_sq.congr (weighted_sq_eq hV d)
  have he : (fun x => d x * localizedFlux μ s V G H d x) =
      fun x => s * (V x * d x ^ 2 + d x * tailCorrection μ G H d x) := by
    funext x
    unfold localizedFlux
    ring
  rw [he]
  refine ⟨(hE.add hR).const_mul s, ?_⟩
  rw [integral_const_mul, integral_add hE hR, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  unfold localizedEnergy at *
  linarith only [(abs_le.mp hbound).1]

omit [SFinite μ] in
/-- The factor term `W` represents the diffusion coefficient times the
factor derivative of the double primitive, restricted to the inner interval. -/
theorem localizedMixed_bound {W ρ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ᵐ x ∂μ, 0 < V x) (hρm : Measurable ρ)
    (hρ : ∀ᵐ x ∂μ, |ρ x| ≤ r)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun x => ρ x * (Real.sqrt (V x) * d x * W x)) μ ∧
    |∫ x, ρ x * (Real.sqrt (V x) * d x * W x) ∂μ| ≤
      r * (Real.sqrt (localizedEnergy μ V d) * Real.sqrt (∫ x, W x ^ 2 ∂μ)) := by
  have hw : Integrable (fun x => Real.sqrt (V x) * d x * W x) μ :=
    hd.integrable_mul hW
  have hdom : ∀ᵐ x ∂μ, |ρ x * (Real.sqrt (V x) * d x * W x)| ≤
      r * |Real.sqrt (V x) * d x * W x| := by
    filter_upwards [hρ] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hi := hw.abs.const_mul r
  refine ⟨hi.mono' (hρm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_,
    (abs_integral_bound hi hdom).trans ?_⟩
  · simpa only [Real.norm_eq_abs] using hdom
  · rw [integral_const_mul]
    have h := abs_product_L2 hd hW
    rw [integral_congr_ae (weighted_sq_eq hV d)] at h
    exact mul_le_mul_of_nonneg_left h hr

omit [SFinite μ] in
/-- Upper bound on the same operator for a bounded profile on a finite
measure space. The constants require no monotonicity of the profile. -/
theorem localizedFlux_square_bound [IsFiniteMeasure μ] {M : ℝ} (s : ℝ)
    (hV : ∀ᵐ x ∂μ, 0 < V x) (hM : ∀ᵐ x ∂μ, V x ≤ M)
    (hVm : Measurable V) (hGm : Measurable G) (hHm : Measurable H) (hdm : Measurable d)
    (hH : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hG : MemLp (fun x => G x / Real.sqrt (V x)) 2 μ)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ) :
    MemLp (localizedFlux μ s V G H d) 2 μ ∧
    (∫ x, localizedFlux μ s V G H d x ^ 2 ∂μ) ≤
      2 * s ^ 2 * (M + μ.real Set.univ * (∫ x, (G x / Real.sqrt (V x)) ^ 2 ∂μ)) *
        localizedEnergy μ V d := by
  obtain ⟨hGd, hGbound⟩ := weightedTail_product hV hG hd
  let C := (∫ x, (G x / Real.sqrt (V x)) ^ 2 ∂μ) * localizedEnergy μ V d
  have hE := hd.integrable_sq.congr (weighted_sq_eq hV d)
  have he : 0 ≤ localizedEnergy μ V d :=
    integral_nonneg_of_ae (hV.mono (fun _ hx => mul_nonneg hx.le (sq_nonneg _)))
  have hb : ∀ᵐ x ∂μ, localizedFlux μ s V G H d x ^ 2 ≤
      2 * s ^ 2 * (M * (V x * d x ^ 2) + C) := by
    filter_upwards [hV, hM, hH] with x hx hmx hh
    have hr : tailCorrection μ G H d x ^ 2 ≤ C := by
      have ha := (tailCorrection_abs_le μ G H d hGd hh).trans hGbound
      have hsq := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
      rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), Real.sq_sqrt he] at hsq
      exact hsq
    have hv := mul_le_mul_of_nonneg_right hmx (mul_nonneg hx.le (sq_nonneg (d x)))
    have hu : (V x * d x + tailCorrection μ G H d x) ^ 2 ≤
        2 * (M * (V x * d x ^ 2) + C) := by
      nlinarith only [hv, hr, sq_nonneg (V x * d x - tailCorrection μ G H d x)]
    unfold localizedFlux
    rw [mul_pow, mul_comm 2 (s ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hm : Measurable (localizedFlux μ s V G H d) :=
    measurable_const.mul ((hVm.mul hdm).add (tailCorrection_measurable hGm hHm hdm))
  have hi : Integrable (fun x => 2 * s ^ 2 * (M * (V x * d x ^ 2) + C)) μ :=
    ((hE.const_mul M).add (integrable_const C)).const_mul (2 * s ^ 2)
  have hs : Integrable (fun x => localizedFlux μ s V G H d x ^ 2) μ := by
    refine hi.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs,
    (integral_mono_ae hs hi hb).trans ?_⟩
  rw [integral_const_mul, integral_add (hE.const_mul M) (integrable_const C),
    integral_const_mul, integral_const, smul_eq_mul]
  unfold C localizedEnergy
  exact le_of_eq (by ring)

/-- A determinant bound for the two interacting quadratic terms. -/
theorem comparison_quadratic_reserve (X Y r δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : δ < 1 - r ^ 2) :
    (1 - δ - r ^ 2) / 2 * (X ^ 2 + Y ^ 2) ≤
      (1 - δ) * X ^ 2 + Y ^ 2 - 2 * r * X * Y := by
  have hpos : 0 ≤ (1 - δ) * X ^ 2 + Y ^ 2 - 2 * r * X * Y := by
    have hc : 0 ≤ 1 - δ - r ^ 2 := by linarith only [hgap]
    nlinarith only [sq_nonneg (Y - r * X), mul_nonneg hc (sq_nonneg X)]
  nlinarith only [sq_nonneg ((1 - δ) * X - r * Y), sq_nonneg (Y - r * X),
    mul_nonneg hδ hpos]

/-- Joint coercivity of the localized flux and the principal mixed integral.
The factor `(1 - localizationLoss μ V G - r^2)/2` is strictly positive by
`hgap`. The two square energies remain available for the lower-order terms. -/
theorem localizedFlux_mixed_coercivity {s r : ℝ} {ρ W : ℝ → ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hV : ∀ᵐ x ∂μ, 0 < V x)
    (hGm : Measurable G) (hHm : Measurable H) (hdm : Measurable d)
    (hH : ∀ᵐ x ∂μ, H x ∈ Set.Icc (0 : ℝ) 1)
    (hi : MemLp (fun x => 1 / Real.sqrt (V x)) 2 μ)
    (hG : MemLp (fun x => G x / Real.sqrt (V x)) 2 μ)
    (hd : MemLp (fun x => Real.sqrt (V x) * d x) 2 μ)
    (hρm : Measurable ρ) (hρ : ∀ᵐ x ∂μ, |ρ x| ≤ r) (hW : MemLp W 2 μ)
    (hgap : localizationLoss μ V G < 1 - r ^ 2) :
    (1 - localizationLoss μ V G - r ^ 2) / 2 *
        (s * localizedEnergy μ V d + (∫ x, W x ^ 2 ∂μ)) ≤
      (∫ x, d x * localizedFlux μ s V G H d x ∂μ) + (∫ x, W x ^ 2 ∂μ) -
        2 * Real.sqrt s * |∫ x, ρ x * (Real.sqrt (V x) * d x * W x) ∂μ| := by
  have hflux := (localizedFlux_coercivity hs hV hGm hHm hdm hH hi hG hd).2
  have hmix := (localizedMixed_bound hr hV hρm hρ hd hW).2
  have hE : 0 ≤ localizedEnergy μ V d := by
    unfold localizedEnergy
    exact integral_nonneg_of_ae (hV.mono (fun _ hx => mul_nonneg hx.le (sq_nonneg _)))
  have hW2 : 0 ≤ ∫ x, W x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hδ : 0 ≤ localizationLoss μ V G := by
    unfold localizationLoss
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h := comparison_quadratic_reserve
    (Real.sqrt s * Real.sqrt (localizedEnergy μ V d)) (Real.sqrt (∫ x, W x ^ 2 ∂μ))
    r _ hδ hgap
  rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hE, Real.sq_sqrt hW2] at h
  refine h.trans ?_
  have hscale : 0 ≤ 2 * Real.sqrt s := by positivity
  linarith only [hflux, mul_le_mul_of_nonneg_left hmix hscale]

end

end LSV.Calibration.Comparison
