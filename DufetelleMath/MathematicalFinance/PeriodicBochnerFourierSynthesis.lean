/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierTranslation
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! Synthesis from time-dependent square-summable Fourier coefficients. -/

open MeasureTheory Filter LSV.CommonMarginal
open scoped InnerProductSpace ENNReal Topology

namespace DufetelleMath.MathematicalFinance

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private abbrev Freq := Fin 2 → ℤ
private abbrev TimeCoefficients := ↥(Lp ℂ 2 μ)
private abbrev TimeFields := ↥(Lp TorusState 2 μ)

private abbrev b := UnitAddTorus.mFourierBasis (d := Fin 2)

private def modeCLM (n : Freq) : ℂ →L[ℂ] TorusState :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (b n))

/-- Include a scalar time path in one spatial Fourier mode. -/
def unitTorusBochnerModeEmbed (n : Freq) : TimeCoefficients μ →ₗᵢ[ℂ] TimeFields μ where
  toLinearMap := ((modeCLM n).compLpL 2 μ).toLinearMap
  norm_map' f := by
    let w := (modeCLM n).compLpL 2 μ f
    have hw : ∀ᵐ t ∂μ, ‖w t‖ = ‖f t‖ := by
      filter_upwards [(modeCLM n).coeFn_compLpL (p := 2) f] with t ht
      change w t = (modeCLM n) (f t) at ht
      rw [ht]
      change ‖f t • b n‖ = ‖f t‖
      rw [norm_smul,b.orthonormal.norm_eq_one,mul_one]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hw.mono (fun t ht => ht.le)))
      (Lp.norm_le_norm_of_ae_le (hw.mono (fun t ht => ht.ge)))

/-- Extract the coefficient path of a spatial Fourier mode. -/
def unitTorusBochnerCoefficient (n : Freq) : TimeFields μ →L[ℂ] TimeCoefficients μ :=
  (innerSL ℂ (b n : TorusState)).compLpL 2 μ

/-- Almost-everywhere evaluation of a single spatial mode in Bochner time. -/
theorem unitTorusBochnerModeEmbed_ae (n : Freq) (f : TimeCoefficients μ) :
    unitTorusBochnerModeEmbed μ n f =ᵐ[μ] fun t => f t • b n :=
  (modeCLM n).coeFn_compLpL (p := 2) f

/-- Almost-everywhere evaluation of a Bochner Fourier coefficient path. -/
theorem unitTorusBochnerCoefficient_ae (n : Freq) (q : TimeFields μ) :
    unitTorusBochnerCoefficient μ n q =ᵐ[μ] fun t => ⟪b n,q t⟫_ℂ :=
  (innerSL ℂ (b n : TorusState)).coeFn_compLpL (p := 2) q

private theorem unitTorusBochnerModeOrthogonal :
    OrthogonalFamily ℂ (fun _ : Freq => TimeCoefficients μ) (unitTorusBochnerModeEmbed μ) := by
  intro i j hij f g
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ t, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [unitTorusBochnerModeEmbed_ae μ i f, unitTorusBochnerModeEmbed_ae μ j g] with t hi hj
      rw [hi,hj,inner_smul_left,inner_smul_right,b.orthonormal.inner_eq_zero hij,mul_zero,mul_zero]
    _ = _ := integral_zero _ _

private theorem unitTorusBochnerCoefficient_embed_same (n : Freq) (f : TimeCoefficients μ) :
    unitTorusBochnerCoefficient μ n (unitTorusBochnerModeEmbed μ n f) = f := by
  apply Lp.ext
  filter_upwards [unitTorusBochnerCoefficient_ae μ n (unitTorusBochnerModeEmbed μ n f),
    unitTorusBochnerModeEmbed_ae μ n f] with t hC hI
  rw [hC,hI,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  simp

private theorem unitTorusBochnerCoefficient_embed_other (n m : Freq) (h : n ≠ m) (f : TimeCoefficients μ) :
    unitTorusBochnerCoefficient μ n (unitTorusBochnerModeEmbed μ m f) = 0 := by
  apply Lp.ext
  filter_upwards [unitTorusBochnerCoefficient_ae μ n (unitTorusBochnerModeEmbed μ m f),
    unitTorusBochnerModeEmbed_ae μ m f, Lp.coeFn_zero ℂ 2 μ] with t hC hI hZ
  rw [hC,hI,hZ,Pi.zero_apply,inner_smul_right,b.orthonormal.inner_eq_zero h,mul_zero]

/-- The collection of Bochner Fourier coefficient paths determines the field. -/
theorem unitTorusBochnerCoefficient_injective :
    Function.Injective (fun q : TimeFields μ => fun n : Freq => unitTorusBochnerCoefficient μ n q) := by
  intro u v h
  have hmode (n : Freq) : ∀ᵐ t ∂μ, ⟪b n,u t⟫_ℂ = ⟪b n,v t⟫_ℂ := by
    have hnv : unitTorusBochnerCoefficient μ n u = unitTorusBochnerCoefficient μ n v := congrFun h n
    exact (unitTorusBochnerCoefficient_ae μ n u).symm.trans
      (hnv ▸ unitTorusBochnerCoefficient_ae μ n v)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hmode] with t ht
  apply b.repr.injective
  ext n
  simp only [HilbertBasis.repr_apply_apply]
  exact ht n

/-- Square summability of the coefficient paths implies convergence of
the finite Bochner mode sums. -/
theorem summable_unitTorusBochner_modeEmbed (c : Freq → TimeCoefficients μ)
    (hc : Summable (fun n => ‖c n‖^2)) :
    Summable (fun n => unitTorusBochnerModeEmbed μ n (c n)) :=
  ((unitTorusBochnerModeOrthogonal μ).summable_iff_norm_sq_summable c).mpr hc

set_option maxHeartbeats 1400000 in
/-- A square-summable family of Bochner coefficient paths synthesizes a
Bochner field with exactly those coefficients and the same norm budget. -/
theorem exists_unitTorusBochner_synthesis (c : Freq → TimeCoefficients μ)
    (hc : Summable (fun n => ‖c n‖^2)) :
    ∃ u : TimeFields μ, (∀ n, unitTorusBochnerCoefficient μ n u = c n) ∧
      ‖u‖^2 = ∑' n, ‖c n‖^2 := by
  let w (n : Freq) := unitTorusBochnerModeEmbed μ n (c n)
  have ho := unitTorusBochnerModeOrthogonal μ
  have hs : Summable w := summable_unitTorusBochner_modeEmbed μ c hc
  refine ⟨∑' n, w n, ?_, ?_⟩
  · intro n
    rw [(unitTorusBochnerCoefficient μ n).map_tsum hs]
    calc
      _ = unitTorusBochnerCoefficient μ n (w n) := tsum_eq_single n
        (fun m hm => unitTorusBochnerCoefficient_embed_other μ n m (Ne.symm hm) (c m))
      _ = _ := unitTorusBochnerCoefficient_embed_same μ n (c n)
  · exact tendsto_nhds_unique (hs.hasSum.norm.pow 2)
      (hc.hasSum.congr (fun S => (ho.norm_sum c S).symm))

private theorem norm_unitTorusBochnerCoefficient_sq (q : TimeFields μ) (n : Freq) :
    ‖unitTorusBochnerCoefficient μ n q‖^2 = unitTorusBochnerModeWeight q n := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [unitTorusBochnerCoefficient_ae μ n q] with t ht
  rw [ht,real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1200000 in
/-- The Bochner Fourier coefficients of any square-integrable field
satisfy Bessel's bound on every finite set of modes. -/
theorem unitTorusBochner_coefficient_squareSum_le (q : TimeFields μ) (S : Finset Freq) :
    (∑ n ∈ S, ‖unitTorusBochnerCoefficient μ n q‖^2) ≤ ‖q‖^2 := by
  simp only [norm_unitTorusBochnerCoefficient_sq]
  change (∑ n ∈ S, ∫ t, ‖⟪b n,q t⟫_ℂ‖^2 ∂μ) ≤ ‖q‖^2
  rw [← integral_finsetSum S (fun n _ => integrable_unitTorusBochner_mode_norm_sq q n)]
  have e : ‖q‖^2 = ∫ t, ‖q t‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [e]
  apply integral_mono
  · exact integrable_finsetSum _ fun n _ => integrable_unitTorusBochner_mode_norm_sq q n
  · exact (Lp.memLp q).integrable_norm_pow (by norm_num)
  · exact fun t => b.orthonormal.sum_inner_products_le (q t)

/-- The spatial Fourier coefficient paths of every Bochner field are square summable. -/
theorem summable_unitTorusBochner_coefficient_sq (q : TimeFields μ) :
    Summable (fun n => ‖unitTorusBochnerCoefficient μ n q‖^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (unitTorusBochner_coefficient_squareSum_le μ q)

/-- A Bochner field is the strong limit of the finite sums of its Fourier
coefficient paths. -/
theorem hasSum_unitTorusBochner_modeEmbed_coefficient (q : TimeFields μ) :
    HasSum (fun n => unitTorusBochnerModeEmbed μ n (unitTorusBochnerCoefficient μ n q)) q := by
  let c := fun n => unitTorusBochnerCoefficient μ n q
  have hc := summable_unitTorusBochner_coefficient_sq μ q
  have h := summable_unitTorusBochner_modeEmbed μ c hc
  convert h.hasSum using 1
  apply unitTorusBochnerCoefficient_injective μ
  funext n
  change c n = unitTorusBochnerCoefficient μ n (∑' i, unitTorusBochnerModeEmbed μ i (c i))
  rw [(unitTorusBochnerCoefficient μ n).map_tsum h,tsum_eq_single n]
  · exact (unitTorusBochnerCoefficient_embed_same μ n (c n)).symm
  · exact fun i hi => unitTorusBochnerCoefficient_embed_other μ n i hi.symm (c i)

set_option maxHeartbeats 1400000 in
/-- The spatial difference quotient bound synthesizes a field with the
differentiated Fourier coefficients, with the same norm budget. -/
theorem exists_unitTorusBochner_derivative_field_of_differenceBound
    (axis : Fin 2) (q : TimeFields μ) (B : ℝ)
    (hB : ∀ᶠ δ in 𝓝[≠] 0, ‖((δ⁻¹ : ℝ) : ℂ) •
      (unitTorusBochnerTranslation μ (unitTorusAxisShift axis δ) q - q)‖^2 ≤ B) :
    ∃ v : TimeFields μ,
      (∀ n : Freq, unitTorusBochnerCoefficient μ n v =
        ((2 * Real.pi * n axis : ℝ) • Complex.I) • unitTorusBochnerCoefficient μ n q) ∧
      ‖v‖^2 ≤ B := by
  obtain ⟨hs,hb⟩ := unitTorusBochner_derivativeModes_of_differenceQuotient_bound axis q B hB
  let c (n : Freq) := ((2 * Real.pi * n axis : ℝ) • Complex.I) • unitTorusBochnerCoefficient μ n q
  have hc (n : Freq) : ‖c n‖^2 = unitTorusBochnerModeWeight q n * (2 * Real.pi * n axis)^2 := by
    simp only [c,norm_smul,Complex.norm_I,one_mul,mul_pow,norm_unitTorusBochnerCoefficient_sq,
      Real.norm_eq_abs,sq_abs,mul_comm]
  have hs' : Summable (fun n => ‖c n‖^2) := by simpa only [hc] using hs
  obtain ⟨v,hv,hvB⟩ := exists_unitTorusBochner_synthesis μ c hs'
  exact ⟨v,hv,hvB.le.trans (by simpa only [hc] using hb)⟩

end
end DufetelleMath.MathematicalFinance
