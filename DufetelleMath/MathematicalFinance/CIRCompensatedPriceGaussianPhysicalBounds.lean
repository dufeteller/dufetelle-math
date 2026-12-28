/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianPhysicalPaths

/-! Uniform physical coefficient bounds on the compensated Gaussian reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical divergence form has coefficients continuous in time and smooth in price. -/
theorem contDiff_cirGaussianCompensatedDriftPath {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (cirGaussianCompensatedDriftPath ha hb t) := by
  have hOne : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have h := (hOne.add (contDiff_cirGaussianCompensatedPriceDensity_jetRatio hb 1 (a*t))).const_smul (a/2)
  exact h

/-- The compensated correlation has the same spatial smoothness as the physical drift. -/
theorem contDiff_cirGaussianCompensatedCorrelationPath {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (ν ξ θ : ℝ) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (cirGaussianCompensatedCorrelationPath ha hb ν ξ θ t) :=
  (contDiff_cirGaussianCompensatedDriftPath ha hb t).const_smul (Real.sqrt θ/(ν*ξ*Real.sqrt a))

/-- The compensated time multiplier has the physical logarithmic time derivative at positive times. -/
theorem cirGaussianCompensatedReactionPath_eq_timeScore {a b T : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (t : Icc (0 : ℝ) T) (ht : 0 < (t : ℝ)) (x : ℝ) :
    cirGaussianCompensatedReactionPath ha.le hb t x =
      deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t/cirGaussianCompensatedPriceDensityAt a b t x := by
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  let v := (a*(t : ℝ)).toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  have hQ : 0 < Q x := (cirConvolvedStationaryPriceDensity_normalized hb P).1 x
  have hTime := hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet hb (mul_pos ha ht) 0 x
  have haD : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id (t : ℝ)).const_mul a
  have hDeriv := (hTime.comp (t : ℝ) haD).deriv
  simp only [iteratedDeriv_zero,zero_add] at hDeriv
  change deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t =
    (iteratedDeriv 1 Q x+iteratedDeriv 2 Q x)/2*a at hDeriv
  change (a/2)*(iteratedDeriv 1 Q x/Q x+iteratedDeriv 2 Q x/Q x) = _
  rw [hDeriv]
  ring

/-- A common physical envelope controls both local forms and the complete light form. -/
theorem exists_cirGaussianCompensatedPhysicalPath_bounds {b ν ξ θ : ℝ} (hb : 1 ≤ b)
    (hν : 0 < ν) (hξ : 0 < ξ) (hθ : 0 < θ) :
    ∃ D₀ R₀ Q₀ : ℝ, 0 ≤ D₀ ∧ 0 ≤ R₀ ∧ 0 ≤ Q₀ ∧
      ∀ {a T : ℝ} (ha : 0 < a), a ≤ 1 → ∀ (t : Icc (0 : ℝ) T) (x j : ℝ),
        |cirGaussianCompensatedDriftPath ha.le hb t x|+|deriv (cirGaussianCompensatedDriftPath ha.le hb t) x| ≤ D₀*a ∧
        |cirGaussianCompensatedCorrelationPath ha.le hb ν ξ θ t x| ≤ Real.sqrt a*Real.sqrt θ*(1+b)/(2*ν*ξ) ∧
        |cirGaussianCompensatedCorrelationPath ha.le hb ν ξ θ t x|+
          |deriv (cirGaussianCompensatedCorrelationPath ha.le hb ν ξ θ t) x| ≤ R₀ ∧
        |cirGaussianCompensatedTestScorePath ha.le hb j t x| ≤ b+1 ∧
        |cirGaussianCompensatedReactionPath ha.le hb t x| ≤ Q₀ := by
  obtain ⟨C,hC,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb 2
  let D₀ := (1+2*C+C^2)/2
  let M := Real.sqrt θ/(ν*ξ)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨D₀,M*D₀,C,hD₀,mul_nonneg hM hD₀,hC,?_⟩
  intro a T ha ha₁ t x j
  let w := a*(t : ℝ)
  let v := w.toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  let Q := cirGaussianCompensatedPriceDensity b v
  let R (k : ℕ) (z : ℝ) := cirGaussianCompensatedPriceDensity_jetRatio b k w z
  let D := cirGaussianCompensatedDriftPath ha.le hb t
  let ρ := cirGaussianCompensatedCorrelationPath ha.le hb ν ξ θ t
  have hR (k : ℕ) (hk : k ≤ 2) : |R k x| ≤ C := by
    have hPos : 0 < Q x := (h P).1 x
    have hJ : ‖iteratedDeriv k Q x‖ ≤ C*Q x := ((h P).2 k hk x).2
    change |iteratedDeriv k Q x/Q x| ≤ C
    rw [abs_div,abs_of_pos hPos,div_le_iff₀ hPos]
    exact hJ
  have hSharp : |R 1 x| ≤ b := by
    have hEq : R 1 x = deriv Q x/Q x := by
      change iteratedDeriv 1 Q x/Q x = _
      rw [iteratedDeriv_one]
    rw [hEq]
    exact abs_cirConvolvedStationaryPriceDensity_score_le hb P x
  have hDx : HasDerivAt D ((a/2)*(R 2 x-R 1 x*R 1 x)) x :=
    ((hasDerivAt_cirGaussianCompensatedPriceDensity_jetRatio hb 1 w x).const_add 1).const_mul (a/2)
  have haHalf : 0 ≤ a/2 := by positivity
  have hR₁ : |1+R 1 x| ≤ 1+C := by
    exact (abs_add_le ..).trans (by rw [abs_one]; gcongr; exact hR 1 (by omega))
  have hR₂ : |R 2 x-R 1 x*R 1 x| ≤ C+C^2 := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,pow_two]
    exact add_le_add (hR 2 le_rfl) (mul_le_mul (hR 1 (by omega)) (hR 1 (by omega)) (abs_nonneg _) hC)
  have hDb : |D x|+|deriv D x| ≤ D₀*a := by
    rw [hDx.deriv]
    change |(a/2)*(1+R 1 x)|+|(a/2)*(R 2 x-R 1 x*R 1 x)| ≤ _
    simp only [abs_mul,abs_of_nonneg haHalf]
    calc
      _ ≤ (a/2)*(1+C)+(a/2)*(C+C^2) := add_le_add
        (mul_le_mul_of_nonneg_left hR₁ haHalf) (mul_le_mul_of_nonneg_left hR₂ haHalf)
      _ = _ := by dsimp [D₀]; ring
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hρD : ρ = fun z => (M/Real.sqrt a)*D z := by
    funext z
    change (Real.sqrt θ/(ν*ξ*Real.sqrt a))*D z = _
    rw [div_div]
  have hρb : |ρ x| ≤ Real.sqrt a*Real.sqrt θ*(1+b)/(2*ν*ξ) := by
    rw [hρD]
    change |(M/Real.sqrt a)*((a/2)*(1+R 1 x))| ≤ _
    rw [abs_mul,abs_of_nonneg (div_nonneg hM hs.le),abs_mul,abs_of_nonneg haHalf]
    have hb' : |1+R 1 x| ≤ 1+b := (abs_add_le ..).trans (by rw [abs_one]; gcongr)
    calc
      _ ≤ (M/Real.sqrt a)*((a/2)*(1+b)) := by gcongr
      _ = _ := by
        dsimp only [M]
        field_simp [hν.ne',hξ.ne',hs.ne']
        rw [Real.sq_sqrt ha.le]
  have hρx := (hDx.const_mul (M/Real.sqrt a))
  have hρderiv : deriv ρ x = (M/Real.sqrt a)*deriv D x := by
    rw [hρD,hρx.deriv,hDx.deriv]
  have hρB : |ρ x|+|deriv ρ x| ≤ M*D₀ := by
    rw [hρderiv,hρD]
    change |(M/Real.sqrt a)*D x|+|(M/Real.sqrt a)*deriv D x| ≤ _
    simp only [abs_mul,abs_of_nonneg (div_nonneg hM hs.le)]
    rw [← mul_add]
    calc
      _ ≤ (M/Real.sqrt a)*(D₀*a) := mul_le_mul_of_nonneg_left hDb (div_nonneg hM hs.le)
      _ = M*D₀*Real.sqrt a := by
        field_simp [hs.ne']
        rw [Real.sq_sqrt ha.le]
        ring
      _ ≤ M*D₀ := mul_le_of_le_one_right (mul_nonneg hM hD₀) (Real.sqrt_le_one.mpr ha₁)
  have hLb : |cirGaussianCompensatedTestScorePath ha.le hb j t x| ≤ b+1 := by
    change |R 1 x-cirPriceBandScore j x| ≤ _
    exact (abs_sub ..).trans (add_le_add hSharp (norm_cirPriceBandScore_le j x))
  have hqb : |cirGaussianCompensatedReactionPath ha.le hb t x| ≤ C := by
    change |(a/2)*(R 1 x+R 2 x)| ≤ C
    rw [abs_mul,abs_of_nonneg haHalf]
    calc
      _ ≤ (a/2)*(C+C) := mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (hR 1 (by omega)) (hR 2 le_rfl))) haHalf
      _ = a*C := by ring
      _ ≤ C := mul_le_of_le_one_left hC ha₁
  exact ⟨hDb,hρb,hρB,hLb,hqb⟩

end DufetelleMath.MathematicalFinance
