/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PositiveContract
import LSV.StrongExistence.FactorFirstPricePrefactor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Compact coefficient bounds for the original positive scalar factor. -/

open MeasureTheory Set Filter
set_option autoImplicit false

namespace LSV.PositiveFactor.Scaffold

open LSV.Heston

/-- On every compact interval inside the positive domain, (P1)–(P2)
supply the same bounded drift, ellipticity and uniform spatial
Lipschitz estimates as required in the scalar uniqueness argument.
The full-measure time set is independent of the two states compared. -/
theorem PositiveInput.local_scalar_factor_bounds
    {A : LocalVariance} {P : PositiveParameters} (F : PositiveInput A P)
    (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ B c C L : ℝ, 0 ≤ B ∧ 0 < c ∧ 0 ≤ C ∧ 0 ≤ L ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 A.T),
        (∀ y ∈ Icc l u, |F.mu (t,y)| ≤ B ∧ c ≤ F.s (t,y) * Real.sqrt y ∧
          F.s (t,y) * Real.sqrt y ≤ C) ∧
        ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
          |F.s (t,x) * Real.sqrt x - F.s (t,y) * Real.sqrt y| ≤ L * |x-y| := by
  let B := P.Cmu * (1 + u)
  let c := (P.sMinus / (1 + u) ^ P.lambda) * Real.sqrt l
  let C := P.sPlus * Real.sqrt u
  let K := P.L * (1 + u ^ P.d) / l
  let L := K * Real.sqrt u + P.sPlus * (2 * Real.sqrt l)⁻¹
  have hu := hl.trans_le hlu
  have hK : 0 ≤ K := div_nonneg
    (mul_nonneg P.L_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hu.le _))) hl.le
  have hD : ∀ᵐ w : ℝ × ℝ ∂(volume.restrict (Icc 0 A.T)).prod (volume.restrict (Icc l u)),
      |w.2 * deriv (fun y => F.s (w.1,y)) w.2| ≤ P.L * (1 + w.2 ^ P.d) := by
    have hsub : Icc (0 : ℝ) A.T ×ˢ Icc l u ⊆
        {w : ℝ × ℝ | w.1 ∈ Icc 0 A.T ∧ 0 < w.2} := by
      intro w hw
      exact ⟨hw.1, hl.trans_le hw.2.1⟩
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset hsub F.P2_derivative
  refine ⟨B,c,C,L,?_,?_,?_,?_,?_⟩
  · exact mul_nonneg P.Cmu_nonneg (by positivity)
  · dsimp [c]
    exact mul_pos (div_pos P.sMinus_pos (Real.rpow_pos_of_pos (by positivity) _)) (Real.sqrt_pos.mpr hl)
  · exact mul_nonneg P.sPlus_pos.le (Real.sqrt_nonneg _)
  · exact add_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))
      (mul_nonneg P.sPlus_pos.le (inv_nonneg.mpr (by positivity)))
  filter_upwards [F.P2_lipschitz,Measure.ae_ae_of_ae_prod hD,
    ae_restrict_mem measurableSet_Icc] with t hs0 hdt ht
  have hsBound (y : ℝ) (hy : y ∈ Icc l u) :
      0 < F.s (t,y) ∧ F.s (t,y) ≤ P.sPlus :=
    ⟨F.s_pos t ht y (hl.trans_le hy.1),(F.P2_values t ht y (hl.trans_le hy.1)).2⟩
  constructor
  · intro y hy
    have hyp := hl.trans_le hy.1
    have hpower : (1+y)^P.lambda ≤ (1+u)^P.lambda :=
      Real.rpow_le_rpow (by positivity) (by linarith [hy.2]) P.lambda_nonneg
    have hS := (div_le_div_of_nonneg_left P.sMinus_pos.le (Real.rpow_pos_of_pos (by positivity) _)
      hpower).trans (F.P2_values t ht y hyp).1
    exact ⟨((F.P1 t ht y hyp).2).trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) P.Cmu_nonneg),
      mul_le_mul hS (Real.sqrt_le_sqrt hy.1) (Real.sqrt_nonneg _) (hsBound y hy).1.le,
      mul_le_mul (hsBound y hy).2 (Real.sqrt_le_sqrt hy.2) (Real.sqrt_nonneg _) P.sPlus_pos.le⟩
  · intro x hx y hy
    obtain ⟨k,hk⟩ := hs0 l u hl hlu
    have hac : AbsolutelyContinuousOnInterval (fun z => F.s (t,z)) y x :=
      (hk.mono (uIcc_subset_Icc hy hx)).absolutelyContinuousOnInterval
    have hsub : uIoc y x ⊆ Icc l u := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)
    have hder : ∀ᵐ z ∂volume.restrict (uIoc y x), ‖deriv (fun z => F.s (t,z)) z‖ ≤ K := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdt,
        ae_restrict_mem measurableSet_uIoc] with z hz hzI
      have hzJ := hsub hzI
      have hz₀ := hl.trans_le hzJ.1
      rw [abs_mul, abs_of_pos hz₀] at hz
      have hp := Real.rpow_le_rpow hz₀.le hzJ.2 P.d_nonneg
      have hB := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hp) P.L_nonneg
      rw [Real.norm_eq_abs]
      change _ ≤ P.L * (1 + u ^ P.d) / l
      apply (le_div_iff₀ hl).mpr
      rw [mul_comm |deriv (fun z => F.s (t,z)) z| l]
      calc
        _ ≤ z * |deriv (fun z => F.s (t,z)) z| := mul_le_mul_of_nonneg_right hzJ.1 (abs_nonneg _)
        _ ≤ _ := hz.trans hB
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp hder)
    rw [hac.integral_deriv_eq_sub,Real.norm_eq_abs] at hi
    have hd := sqrt_abs_sub_le_of_pos_lower hl hx.1 hy.1
    have he : F.s (t,x) * Real.sqrt x - F.s (t,y) * Real.sqrt y =
        (F.s (t,x) - F.s (t,y)) * Real.sqrt x +
          F.s (t,y) * (Real.sqrt x - Real.sqrt y) := by ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (hsBound y hy).1]
    have h1 := mul_le_mul hi (Real.sqrt_le_sqrt hx.2) (Real.sqrt_nonneg _)
      (mul_nonneg hK (abs_nonneg _))
    have h2 := mul_le_mul (hsBound y hy).2 hd (abs_nonneg _) P.sPlus_pos.le
    exact (add_le_add h1 h2).trans_eq (by dsimp [L]; ring)

end LSV.PositiveFactor.Scaffold
