/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionNormalization

/-! Spatial smoothness of the compensated convolution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The probability convolution has its full sequence of classical price derivatives. -/
theorem hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet {b : ℝ} (hb : 1 ≤ b)
    (P : Measure ℝ) [IsProbabilityMeasure P] (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k (cirConvolvedStationaryPriceDensity b P))
      (iteratedDeriv (k+1) (cirConvolvedStationaryPriceDensity b P) x) x := by
  obtain ⟨C,hC,hQ⟩ := exists_cirStationaryPriceDensity_relativeDerivBound hb (k+1)
  obtain ⟨_,_,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb (k+1)
  let q := cirStationaryPriceDensity b
  let Q := cirConvolvedStationaryPriceDensity b P
  let B := (∫ y, cirStationaryRawPriceDensity b y)⁻¹
  let F (i : ℕ) (w y : ℝ) := iteratedDeriv i q (w+y)
  have hqC := contDiff_cirStationaryPriceDensity b
  have hqB (w : ℝ) : q w ≤ B := by
    change B*Real.exp (-b*Real.sqrt (1+w^2)) ≤ B
    have hB : 0 ≤ B := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
    have he : -b*Real.sqrt (1+w^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr he) hB).trans_eq (mul_one B)
  have hD (i : ℕ) : Differentiable ℝ (iteratedDeriv i q) := hqC.differentiable_iteratedDeriv i (by simp)
  have hFb (i : ℕ) (hi : i ≤ k+1) (w y : ℝ) : ‖F i w y‖ ≤ C*B :=
    (hQ i hi (w+y)).trans (mul_le_mul_of_nonneg_left (hqB (w+y)) hC)
  have hFi (i : ℕ) (hi : i ≤ k+1) (w : ℝ) : Integrable (F i w) P :=
    (integrable_const (C*B)).mono' (((hD i).continuous.comp
      (continuous_const.add continuous_id)).aestronglyMeasurable) (ae_of_all _ (hFb i hi w))
  have hF (y z : ℝ) : HasDerivAt (fun w => F k w y) (F (k+1) z y) z := by
    rw [show F (k+1) z y = deriv (iteratedDeriv k q) (z+y) by exact congrFun iteratedDeriv_succ (z+y)]
    have he := ((hD k (z+y)).hasDerivAt).comp z ((hasDerivAt_id z).add_const y)
    simpa only [mul_one,id_eq,Function.comp_def,F] using he
  have hDk := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F k) (F' := F (k+1))
    (s := Set.univ) univ_mem (Eventually.of_forall (fun w => (hFi k (by omega) w).aestronglyMeasurable))
    (hFi k (by omega) x) (hFi (k+1) le_rfl x).aestronglyMeasurable
    (ae_of_all _ (fun y w _ => hFb (k+1) le_rfl w y)) (integrable_const (C*B))
    (ae_of_all _ (fun y w _ => hF y w))).2
  have hRep : iteratedDeriv k Q =ᶠ[𝓝 x] fun w => ∫ y, F k w y ∂P :=
    Eventually.of_forall fun w => ((h P).2 k (by omega) w).1
  have he : iteratedDeriv (k+1) Q x = ∫ y, F (k+1) x y ∂P := ((h P).2 (k+1) le_rfl x).1
  exact he.symm ▸ hDk.congr_of_eventuallyEq hRep

/-- The convolved price profile is smooth at any finite order. -/
theorem contDiff_cirConvolvedStationaryPriceDensity {b : ℝ} (hb : 1 ≤ b)
    (P : Measure ℝ) [IsProbabilityMeasure P] : ContDiff ℝ (⊤ : ℕ∞) (cirConvolvedStationaryPriceDensity b P) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _ x
  exact (hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet hb P k x).differentiableAt

end DufetelleMath.MathematicalFinance
