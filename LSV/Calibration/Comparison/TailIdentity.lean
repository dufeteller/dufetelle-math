/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.Coercivity
import Mathlib.Tactic.FieldSimp

/-!
# Identification of the localized operator from two factor laws

For the interval version of the comparison argument, take the slope measure
`σ = volume.restrict (Icc l u)` and the profile equal to its continuous
primitive extended by constants away from the interval. The two probability
laws are unrestricted. In particular either law may charge the endpoints.

Only the slope measure must give zero mass to singletons. This allows strict
inequalities in both the primitive and the tail correction at every threshold.
-/

open MeasureTheory Set

set_option autoImplicit false

namespace LSV.Calibration.Comparison

noncomputable section

/-- Strict upper tail of a finite measure. -/
def strictTail (μ : Measure ℝ) (x : ℝ) : ℝ :=
  μ.real (Ioi x)

/-- Difference of two unweighted upper tails. -/
def signedTail (μ₁ μ₂ : Measure ℝ) (x : ℝ) : ℝ :=
  strictTail μ₁ x - strictTail μ₂ x

/-- Upper tail under the law tilted by the profile and normalized by its moment. -/
def tiltedTail (μ : Measure ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in Ioi x, V u ∂μ) / (∫ u, V u ∂μ)

/-- An integral representation suited to the profile extended by endpoint values. -/
def HasTailPrimitive (σ : Measure ℝ) (c : ℝ) (G V : ℝ → ℝ) : Prop :=
  ∀ u, V u = c + ∫ z, (if z < u then (1 : ℝ) else 0) * G z ∂σ

variable {μ μ₁ μ₂ σ : Measure ℝ} {V G : ℝ → ℝ} {c : ℝ}

theorem strictTail_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (strictTail μ) := by
  apply Antitone.measurable
  intro x y hxy
  exact measureReal_mono (Ioi_subset_Ioi hxy)

theorem signedTail_measurable (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] : Measurable (signedTail μ₁ μ₂) :=
  (strictTail_measurable μ₁).sub (strictTail_measurable μ₂)

theorem tiltedTail_mem_Icc (hi : Integrable V μ) (hV : 0 ≤ᵐ[μ] V)
    (hM : 0 < ∫ u, V u ∂μ) (x : ℝ) :
    tiltedTail μ V x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hV)) hM.le,
    div_le_one_of_le₀ (setIntegral_le_integral hi hV) hM.le⟩

theorem tiltedTail_measurable (hi : Integrable V μ) (hV : 0 ≤ᵐ[μ] V)
    (hM : 0 < ∫ u, V u ∂μ) : Measurable (tiltedTail μ V) := by
  apply Antitone.measurable
  intro x y hxy
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hV)
      (Ioi_subset_Ioi hxy).eventuallySubset) hM.le

variable [SFinite σ]

private def slopeKernel (G : ℝ → ℝ) (u z : ℝ) : ℝ :=
  (if z < u then (1 : ℝ) else 0) * G z

private theorem slopeKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hG : Integrable G σ) :
    Integrable (Function.uncurry (slopeKernel G)) (μ.prod σ) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  refine ((hG.comp_snd μ).indicator hm).congr (ae_of_all _ fun p => ?_)
  simp only [Function.uncurry, slopeKernel, Set.indicator, Set.mem_ofPred_eq,
    ite_mul, one_mul, zero_mul]

private theorem slopeKernel_inner (μ : Measure ℝ) (G : ℝ → ℝ) (z : ℝ) :
    (∫ u, slopeKernel G u z ∂μ) = G z * strictTail μ z := by
  have h : (fun u => slopeKernel G u z) = (Ioi z).indicator (fun _ => G z) := by
    funext u
    simp only [slopeKernel, Set.indicator, Set.mem_Ioi, ite_mul, one_mul, zero_mul]
  rw [h, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private theorem slopeTail_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hG : Integrable G σ) : Integrable (fun z => G z * strictTail μ z) σ := by
  refine (slopeKernel_integrable μ hG).integral_prod_right.congr ?_
  exact ae_of_all _ (slopeKernel_inner μ G)

/-- Integrability of the extended profile against any finite law follows
from the integrable slope, even for laws singular with respect to `σ`. -/
theorem HasTailPrimitive.integrable (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable V μ := by
  refine ((integrable_const c).add (slopeKernel_integrable μ hG).integral_prod_left).congr ?_
  exact ae_of_all _ (fun u => (hV u).symm)

/-- Fubini evaluates the profile moment against an arbitrary finite measure. -/
theorem HasTailPrimitive.moment (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ u, V u ∂μ) = μ.real univ * c + ∫ z, G z * strictTail μ z ∂σ := by
  have hk := slopeKernel_integrable μ hG
  calc
    _ = ∫ u, c + (∫ z, slopeKernel G u z ∂σ) ∂μ :=
      integral_congr_ae (ae_of_all _ hV)
    _ = _ := by
      have hi : Integrable (fun u => ∫ z, slopeKernel G u z ∂σ) μ := hk.integral_prod_left
      rw [integral_add (integrable_const c) hi, integral_const, smul_eq_mul,
        integral_integral_swap hk]
      exact congrArg (μ.real univ * c + ·)
        (integral_congr_ae (ae_of_all _ (slopeKernel_inner μ G)))

omit [SFinite σ] in
private theorem cut_integrable {g : ℝ → ℝ} (hg : Integrable g σ) (x : ℝ) :
    Integrable (fun z => (if x < z then (1 : ℝ) else 0) * g z) σ := by
  refine (hg.indicator (measurableSet_Ioi (a := x))).congr (ae_of_all _ fun z => ?_)
  simp only [Set.indicator, Set.mem_Ioi, ite_mul, one_mul, zero_mul]

/-- Difference of moments uses unweighted tails because both laws have mass one. -/
theorem HasTailPrimitive.moment_sub (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (∫ u, V u ∂μ₁) - (∫ u, V u ∂μ₂) = ∫ z, G z * signedTail μ₁ μ₂ z ∂σ := by
  rw [hV.moment hG μ₁, hV.moment hG μ₂, probReal_univ, probReal_univ, add_sub_add_left_eq_sub,
    ← integral_sub (slopeTail_integrable μ₁ hG) (slopeTail_integrable μ₂ hG)]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => (mul_sub (G z) _ _).symm)

variable [NullSingletonClass σ]

/-- Integration of the strict upper tail of the weighted law. The possible
atom of the factor law at the threshold is excluded on both sides. -/
theorem HasTailPrimitive.tail (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    (∫ u in Ioi x, V u ∂μ) = V x * strictTail μ x +
      ∫ z, (if x < z then (1 : ℝ) else 0) * (G z * strictTail μ z) ∂σ := by
  have hleft : Integrable (fun z => slopeKernel G x z) σ := by
    refine (hG.indicator (measurableSet_Iio (a := x))).congr (ae_of_all _ fun z => ?_)
    simp only [slopeKernel, Set.indicator, Set.mem_Iio, ite_mul, one_mul, zero_mul]
  have hright := cut_integrable (slopeTail_integrable μ hG) x
  have he : (∫ z, G z * strictTail (μ.restrict (Ioi x)) z ∂σ) =
      (∫ z, slopeKernel G x z ∂σ) * strictTail μ x +
        ∫ z, (if x < z then (1 : ℝ) else 0) * (G z * strictTail μ z) ∂σ := by
    rw [← integral_mul_const, ← integral_add (hleft.mul_const (strictTail μ x)) hright]
    apply integral_congr_ae
    filter_upwards [σ.ae_ne x] with z hz
    unfold strictTail slopeKernel
    rw [measureReal_restrict_apply measurableSet_Ioi, Ioi_inter_Ioi]
    rcases lt_or_gt_of_ne hz with h | h
    · simp [max_eq_right h.le, h, h.not_gt]
    · simp [max_eq_left h.le, h, h.not_gt]
  rw [hV.moment hG (μ.restrict (Ioi x)), measureReal_restrict_apply_univ, he, hV x]
  unfold strictTail slopeKernel
  ring

/-- The signed numerator above a threshold, before normalizing the moments. -/
theorem HasTailPrimitive.tail_sub (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (x : ℝ) :
    (∫ u in Ioi x, V u ∂μ₁) - (∫ u in Ioi x, V u ∂μ₂) =
      V x * signedTail μ₁ μ₂ x +
      ∫ z, (if x < z then (1 : ℝ) else 0) * (G z * signedTail μ₁ μ₂ z) ∂σ := by
  rw [hV.tail hG μ₁ x, hV.tail hG μ₂ x, add_sub_add_comm, ← mul_sub,
    ← integral_sub (cut_integrable (slopeTail_integrable μ₁ hG) x)
      (cut_integrable (slopeTail_integrable μ₂ hG) x)]
  unfold signedTail
  simp only [mul_sub]

omit [NullSingletonClass σ] in
private theorem signed_slope_integrable (hG : Integrable G σ) (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Integrable (fun z => G z * signedTail μ₁ μ₂ z) σ := by
  refine ((slopeTail_integrable μ₁ hG).sub (slopeTail_integrable μ₂ hG)).congr ?_
  exact ae_of_all _ (fun z => (mul_sub (G z) _ _).symm)

omit [NullSingletonClass σ] [SFinite σ] in
private theorem correction_split {d : ℝ → ℝ} (H : ℝ → ℝ)
    (hi : Integrable (fun z => G z * d z) σ) (x : ℝ) :
    tailCorrection σ G H d x =
      (∫ z, (if x < z then (1 : ℝ) else 0) * (G z * d z) ∂σ) -
        H x * (∫ z, G z * d z ∂σ) := by
  unfold tailCorrection
  rw [← integral_const_mul, ← integral_sub (cut_integrable hi x) (hi.const_mul (H x))]
  simp only [sub_mul]

/-- Difference of the two calibrated price fluxes over a strict upper tail.
Each law uses its own normalization. -/
def calibratedTailDifference (μ₁ μ₂ : Measure ℝ) (a : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * (∫ u in Ioi x, V u / (∫ z, V z ∂μ₁) ∂μ₁) -
    a * (∫ u in Ioi x, V u / (∫ z, V z ∂μ₂) ∂μ₂)

private theorem normalize_tail_sub (a A B M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    a * (A / M) - a * (B / N) = a / M * ((A - B) - B / N * (M - N)) := by
  field_simp
  ring

variable [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Exact operator identity for two probability measures, with arbitrary
atoms, positive moments, and an integrable signed slope. The second-law
tail in the correction is computed from its actual tilted probability. -/
theorem calibratedTailDifference_eq_localizedFlux (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (hM₁ : 0 < ∫ u, V u ∂μ₁) (hM₂ : 0 < ∫ u, V u ∂μ₂)
    (a x : ℝ) :
    calibratedTailDifference μ₁ μ₂ a V x =
      localizedFlux σ (a / (∫ u, V u ∂μ₁)) V G
        (tiltedTail μ₂ V) (signedTail μ₁ μ₂) x := by
  unfold calibratedTailDifference localizedFlux
  rw [integral_div, integral_div, normalize_tail_sub _ _ _ _ _ hM₁ hM₂,
    hV.tail_sub hG μ₁ μ₂ x, hV.moment_sub hG μ₁ μ₂,
    correction_split _ (signed_slope_integrable hG μ₁ μ₂) x, add_sub_assoc]
  rfl

omit [SFinite σ] [NullSingletonClass σ] in
theorem signedTail_abs_le_one (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (x : ℝ) :
    |signedTail μ₁ μ₂ x| ≤ 1 := by
  have h (ν : Measure ℝ) [IsProbabilityMeasure ν] : strictTail ν x ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ (Ioi x))).trans probReal_univ.le⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (h μ₂).1).trans (h μ₁).2,
    (sub_le_self _ (h μ₁).1).trans (h μ₂).2⟩

omit [SFinite σ] [NullSingletonClass σ] in
theorem weightedSignedTail_memLp (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hi : Integrable V σ) (hV : 0 ≤ᵐ[σ] V) :
    MemLp (fun x => Real.sqrt (V x) * signedTail μ₁ μ₂ x) 2 σ := by
  have hm := hi.aemeasurable.sqrt.aestronglyMeasurable
  have hf : MemLp (fun x => Real.sqrt (V x)) 2 σ := by
    refine (memLp_two_iff_integrable_sq hm).mpr (hi.congr ?_)
    filter_upwards [hV] with x hx
    exact (Real.sq_sqrt hx).symm
  refine hf.of_le (hm.mul (signedTail_measurable μ₁ μ₂).aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  rw [norm_mul, Real.norm_eq_abs (signedTail _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (signedTail_abs_le_one μ₁ μ₂ x)

omit [NullSingletonClass σ] in
theorem HasTailPrimitive.moment_pos (hV : HasTailPrimitive σ c G V)
    (hG : Integrable G σ) (hpos : ∀ u, 0 < V u) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : 0 < ∫ u, V u ∂μ := by
  have hnn : 0 ≤ᵐ[μ] V := ae_of_all _ (fun u => (hpos u).le)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (hV.integrable hG μ)]
  have he : Function.support V = univ := eq_univ_of_forall (fun u => (hpos u).ne')
  rw [he, measure_univ]
  exact zero_lt_one

omit [SFinite σ] in
/-- The localized coercivity estimate applied directly to two probability
laws. Both the positivity of the moments and the weighted square-integrability
of the signed tail follow from the primitive representation. -/
theorem calibratedTailDifference_coercivity [IsFiniteMeasure σ]
    (hV : HasTailPrimitive σ c G V) (hpos : ∀ u, 0 < V u)
    (hGm : Measurable G) (hG : Integrable G σ)
    (hi : MemLp (fun x => 1 / Real.sqrt (V x)) 2 σ)
    (hg : MemLp (fun x => G x / Real.sqrt (V x)) 2 σ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => signedTail μ₁ μ₂ x * calibratedTailDifference μ₁ μ₂ a V x) σ ∧
    a / (∫ u, V u ∂μ₁) * (1 - localizationLoss σ V G) *
        localizedEnergy σ V (signedTail μ₁ μ₂) ≤
      ∫ x, signedTail μ₁ μ₂ x * calibratedTailDifference μ₁ μ₂ a V x ∂σ := by
  have hM₁ := hV.moment_pos hG hpos μ₁
  have hM₂ := hV.moment_pos hG hpos μ₂
  have hnn (ν : Measure ℝ) : 0 ≤ᵐ[ν] V := ae_of_all _ (fun u => (hpos u).le)
  have he := funext (calibratedTailDifference_eq_localizedFlux hV hG hM₁ hM₂ a)
  rw [he]
  exact localizedFlux_coercivity (div_nonneg ha hM₁.le) (ae_of_all σ hpos)
    hGm (tiltedTail_measurable (hV.integrable hG μ₂) (hnn μ₂) hM₂)
    (signedTail_measurable μ₁ μ₂)
    (ae_of_all _ (tiltedTail_mem_Icc (hV.integrable hG μ₂) (hnn μ₂) hM₂)) hi hg
    (weightedSignedTail_memLp μ₁ μ₂ (hV.integrable hG σ) (hnn σ))

omit [SFinite σ] [NullSingletonClass σ] in
private theorem boundedSlope_memLp [IsFiniteMeasure σ] {b L : ℝ} (hb : 0 < b)
    (hV : ∀ x, b ≤ V x) (hi : Integrable V σ)
    (hL : 0 ≤ L) (hm : Measurable G) (hg : ∀ᵐ x ∂σ, |G x| ≤ L) :
    MemLp (fun x => G x / Real.sqrt (V x)) 2 σ := by
  refine MemLp.of_bound (hm.aemeasurable.div hi.aemeasurable.sqrt).aestronglyMeasurable
    (L / Real.sqrt b) ?_
  filter_upwards [hg] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ hL hx (Real.sqrt_pos.mpr hb) (Real.sqrt_le_sqrt (hV x))

/-- The actual two-law flux and the principal correlation term on a compact
interval. The explicit width condition yields a strictly positive joint
reserve. No integrability hypotheses on the two probability laws are needed. -/
theorem calibratedTailDifference_mixed_Icc {l u b L r a : ℝ} {ρ W : ℝ → ℝ}
    (hlu : l ≤ u) (hb : 0 < b) (hL : 0 ≤ L) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hV : HasTailPrimitive (volume.restrict (Icc l u)) c G V)
    (hlower : ∀ x, b ≤ V x) (hGm : Measurable G)
    (hG : ∀ᵐ x ∂volume.restrict (Icc l u), |G x| ≤ L)
    (hρm : Measurable ρ) (hρ : ∀ᵐ x ∂volume.restrict (Icc l u), |ρ x| ≤ r)
    (hW : MemLp W 2 (volume.restrict (Icc l u))) (hgap : L * (u - l) / b < 1 - r ^ 2)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let s := a / (∫ y, V y ∂μ₁)
    let d := signedTail μ₁ μ₂
    (1 - L * (u - l) / b - r ^ 2) / 2 *
        (s * localizedEnergy (volume.restrict (Icc l u)) V d + (∫ x in Icc l u, W x ^ 2)) ≤
      (∫ x in Icc l u, d x * calibratedTailDifference μ₁ μ₂ a V x) +
        (∫ x in Icc l u, W x ^ 2) -
        2 * Real.sqrt s * |∫ x in Icc l u, ρ x * (Real.sqrt (V x) * d x * W x)| := by
  let ν := volume.restrict (Icc l u)
  have hpos (x : ℝ) : 0 < V x := hb.trans_le (hlower x)
  have hnn (μ₀ : Measure ℝ) : 0 ≤ᵐ[μ₀] V := ae_of_all _ (fun x => (hpos x).le)
  have hg : Integrable G ν := by
    refine (integrable_const L).mono' hGm.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hG
  have hM₁ := hV.moment_pos hg hpos μ₁
  have hM₂ := hV.moment_pos hg hpos μ₂
  have hs := div_nonneg ha hM₁.le
  have hVi := hV.integrable hg ν
  have hOne := boundedSlope_memLp (G := fun _ => 1) hb hlower hVi zero_le_one
    measurable_const (ae_of_all _ (fun _ => (abs_one : |(1 : ℝ)| = 1).le))
  have hSlope := boundedSlope_memLp hb hlower hVi hL hGm hG
  have hδ := localizationLoss_Icc_le hlu hb hL (ae_of_all _ hlower) hG
  have hD : 0 ≤ localizedEnergy ν V (signedTail μ₁ μ₂) :=
    integral_nonneg (fun x => mul_nonneg (hpos x).le (sq_nonneg _))
  have hW2 : 0 ≤ ∫ x, W x ^ 2 ∂ν := integral_nonneg (fun x => sq_nonneg _)
  have h := localizedFlux_mixed_coercivity hs hr (ae_of_all ν hpos)
    hGm (tiltedTail_measurable (hV.integrable hg μ₂) (hnn μ₂) hM₂)
    (signedTail_measurable μ₁ μ₂)
    (ae_of_all _ (tiltedTail_mem_Icc (hV.integrable hg μ₂) (hnn μ₂) hM₂)) hOne hSlope
    (weightedSignedTail_memLp μ₁ μ₂ hVi (hnn ν)) hρm hρ hW (hδ.trans_lt hgap)
  have he := funext (calibratedTailDifference_eq_localizedFlux hV hg hM₁ hM₂ a)
  dsimp only
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hs hD) hW2)) h
  linarith only [hδ]

end

end LSV.Calibration.Comparison
