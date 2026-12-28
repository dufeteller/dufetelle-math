/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPriceDensityRelativeDerivatives
import Foundations.Analysis.NoncompactFibreKernelHigher

/-! Spatially averaged reference prices retain the relative derivative bounds. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The probability convolution of the stationary price shape. The kernel
can carry the time-dependent translation and variance of the heat law. -/
noncomputable def cirConvolvedStationaryPriceDensity (b : ℝ) (P : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y, cirStationaryPriceDensity b (x+y) ∂P

/-- The differentiated convolution uses the same relative derivative budget
at every price, independently of the averaging probability. -/
theorem cirConvolvedStationaryPriceDensity_relativeDerivBound {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      (∀ x, 0 < cirConvolvedStationaryPriceDensity b P x) ∧
      ∀ k ≤ n, ∀ x,
        iteratedDeriv k (cirConvolvedStationaryPriceDensity b P) x =
          ∫ y, iteratedDeriv k (cirStationaryPriceDensity b) (x+y) ∂P ∧
        ‖iteratedDeriv k (cirConvolvedStationaryPriceDensity b P) x‖ ≤ C*cirConvolvedStationaryPriceDensity b P x := by
  obtain ⟨C,hC,hQ⟩ := exists_cirStationaryPriceDensity_relativeDerivBound hb n
  refine ⟨C,hC,?_⟩
  intro P _
  let q := cirStationaryPriceDensity b
  let B := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
  let F (k : ℕ) (x y : ℝ) := iteratedDeriv k q (x+y)
  have hq (x : ℝ) : 0 < q x := (cirStationaryPriceDensity_positive_and_mass hb).1 x
  have hB : 0 ≤ B := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hqB (x : ℝ) : q x ≤ B := by
    change B*Real.exp (-b*Real.sqrt (1+x^2)) ≤ B
    have hn : -b*Real.sqrt (1+x^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hn) hB).trans_eq (mul_one B)
  have hS (k : ℕ) : ContDiff ℝ k q := (contDiff_cirStationaryPriceDensity b).of_le le_top
  have hFb (k : ℕ) (hk : k ≤ n) (x y : ℝ) : ‖F k x y‖ ≤ C*B :=
    (hQ k hk (x+y)).trans (mul_le_mul_of_nonneg_left (hqB _) hC)
  have hInt (k : ℕ) (hk : k ≤ n) (x : ℝ) : Integrable (F k x) P := by
    have hCont : Continuous (F k x) := (ContDiff.continuous_iteratedDeriv' k (hS k)).comp (continuous_const.add continuous_id)
    exact (integrable_const (C*B)).mono' hCont.aestronglyMeasurable (ae_of_all _ (hFb k hk x))
  have he (k : ℕ) (hk : k ≤ n) (x : ℝ) :
      iteratedDeriv k (cirConvolvedStationaryPriceDensity b P) x = ∫ y,F k x y ∂P := by
    have hh := iteratedDeriv_integral_of_dominated_fibre_jets P Set.univ isOpen_univ F n
      (fun p hp z _ => hInt p hp z) (fun _ _ => C*B) (fun _ _ => integrable_const _)
      (fun p hp => ae_of_all _ fun y z _ => hFb (p+1) hp z y) (fun p _ => ae_of_all _ fun y z _ => by
        have hd := ContDiff.differentiable_iteratedDeriv' p (hS (p+1)) (z+y)
        have hD := hd.hasDerivAt.comp z ((hasDerivAt_id z).add_const y)
        simpa only [F,Function.comp_def,id_eq,mul_one,iteratedDeriv_succ] using hD)
    change iteratedDeriv k (fun z => ∫ y, q (z+y) ∂P) x = _
    simpa only [F,iteratedDeriv_zero] using hh k hk x (mem_univ _)
  constructor
  · intro x
    change 0 < ∫ y, q (x+y) ∂P
    have hI : Integrable (fun y => q (x+y)) P := by simpa only [F,iteratedDeriv_zero] using hInt 0 (Nat.zero_le n) x
    apply (integral_pos_iff_support_of_nonneg (fun y => (hq (x+y)).le) hI).mpr
    have hSupport : Function.support (fun y => q (x+y)) = univ :=
      eq_univ_of_forall (fun y => (hq (x+y)).ne')
    rw [hSupport,measure_univ]
    exact zero_lt_one
  · intro k hk x
    refine ⟨he k hk x,?_⟩
    rw [he k hk x]
    have hI : Integrable (fun y => C*q (x+y)) P := by
      simpa only [F,iteratedDeriv_zero] using (hInt 0 (Nat.zero_le n) x).const_mul C
    have hbd : ∀ᵐ y ∂P, ‖F k x y‖ ≤ C*q (x+y) := ae_of_all _ fun y => hQ k hk (x+y)
    exact (norm_integral_le_of_norm_le hI hbd).trans_eq (integral_const_mul C (fun y => q (x+y)))

end DufetelleMath.MathematicalFinance
