/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPolynomialOrbits
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianTestScoreOrbits
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities
import DufetelleMath.MathematicalFinance.CIRStationaryBochnerPhysicalBudget

/-! Simultaneous strong price-jet envelopes for the actual compensated physical coefficients. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical coefficient orbits at fixed variance have a common bound for
all finite price jets, uniformly in the price band, time horizon and either weight. -/
theorem exists_cirCompensatedGaussianPhysicalOrbitEnvelope {a b ν rate ξ : ℝ} (ha : 0 < a)
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
      let τ := volume.restrict (Ioc 0 T)
      let p (F : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :=
        cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j F)
      let A := p (ContinuousMap.const _ (BoundedContinuousFunction.const ℝ a))
      let D := p (cirGaussianCompensatedDriftPath ha.le hb)
      let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
      let C := p (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
      let L := p (cirGaussianCompensatedOperatorPriceScorePath ha.le hb j)
      let Q := p (cirGaussianCompensatedReactionPath ha.le hb)
      let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
      ∀ w ∈ ({A,D,C,L,σ,Q} : Set _),
        let O := fun d => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ d w
        ContDiff ℝ n O ∧ ∀ k ≤ n, ‖iteratedDeriv k O 0‖ ≤ M := by
  let pA : MvPolynomial ℕ ℝ := MvPolynomial.C a
  let pD : MvPolynomial ℕ ℝ := MvPolynomial.C (a/2)*(1+MvPolynomial.X 1)
  let pC : MvPolynomial ℕ ℝ := MvPolynomial.C (1/ν)*pD
  let pQ : MvPolynomial ℕ ℝ := MvPolynomial.C (a/2)*(MvPolynomial.X 1+MvPolynomial.X 2)
  obtain ⟨MA,hMA,hA⟩ := exists_cirCompensatedGaussian_polynomialPath_orbits hb pA n
  obtain ⟨MD,hMD,hD⟩ := exists_cirCompensatedGaussian_polynomialPath_orbits hb pD n
  obtain ⟨MC,hMC,hC⟩ := exists_cirCompensatedGaussian_polynomialPath_orbits hb pC n
  obtain ⟨MQ,hMQ,hQ⟩ := exists_cirCompensatedGaussian_polynomialPath_orbits hb pQ n
  obtain ⟨ML,hML,hL⟩ := exists_cirCompensatedGaussian_operatorScorePath_orbits hb n
  let M := 1+MA+MD+MC+ML+MQ
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hv : 0 < ν := zero_lt_one.trans hν
  refine ⟨M,hM,?_⟩
  intro T hT j heavy τ p A D ρ C L Q σ w hw
  let I := Icc (0 : ℝ) T
  let O := fun w d => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ d w
  have hAeq : cirCompensatedGaussian_polynomialPath (T := T) ha.le hb pA =
      ContinuousMap.const I (BoundedContinuousFunction.const ℝ a) := by
    ext t x
    rw [cirCompensatedGaussian_polynomialPath_apply]
    exact MvPolynomial.eval_C _
  have hCeq : cirCompensatedGaussian_polynomialPath (T := T) ha.le hb pC =
      cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ := by
    ext t x
    rw [cirCompensatedGaussian_polynomialPath_apply,
      cirGaussianCompensatedCovariancePath_eq ha hb hv hr hξ t x]
    change MvPolynomial.eval _ (MvPolynomial.C (1/ν)*pD) = _
    rw [map_mul,MvPolynomial.eval_C,← cirCompensatedGaussian_polynomialPath_apply ha.le hb pD t x,
      cirCompensatedGaussian_polynomialPath_drift]
    ring
  have hA' : ContDiff ℝ n (O A) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O A) 0‖ ≤ MA := by
    have he := @hA ν rate a T hν hr ha.le hT j heavy
    refine ⟨?_,fun k hk => ?_⟩
    · simpa only [O,A,p,Function.iterate_zero,id_eq,hAeq] using he.1
    · simpa only [O,A,p,Function.iterate_zero,id_eq,hAeq] using (he.2 k hk).2
  have hD' : ContDiff ℝ n (O D) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O D) 0‖ ≤ MD := by
    have he := @hD ν rate a T hν hr ha.le hT j heavy
    refine ⟨?_,fun k hk => ?_⟩
    · simpa only [O,D,p,pD,Function.iterate_zero,id_eq,cirCompensatedGaussian_polynomialPath_drift] using he.1
    · simpa only [O,D,p,pD,Function.iterate_zero,id_eq,cirCompensatedGaussian_polynomialPath_drift] using (he.2 k hk).2
  have hC' : ContDiff ℝ n (O C) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O C) 0‖ ≤ MC := by
    have he := @hC ν rate a T hν hr ha.le hT j heavy
    refine ⟨?_,fun k hk => ?_⟩
    · simpa only [O,C,p,Function.iterate_zero,id_eq,hCeq] using he.1
    · simpa only [O,C,p,Function.iterate_zero,id_eq,hCeq] using (he.2 k hk).2
  have hQ' : ContDiff ℝ n (O Q) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O Q) 0‖ ≤ MQ := by
    have he := @hQ ν rate a T hν hr ha.le hT j heavy
    refine ⟨?_,fun k hk => ?_⟩
    · simpa only [O,Q,p,pQ,Function.iterate_zero,id_eq,cirCompensatedGaussian_polynomialPath_reaction] using he.1
    · simpa only [O,Q,p,pQ,Function.iterate_zero,id_eq,cirCompensatedGaussian_polynomialPath_reaction] using (he.2 k hk).2
  have hL' : ContDiff ℝ n (O L) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O L) 0‖ ≤ ML := @hL ν rate a T hν hr ha.le hT j heavy
  have hσ' : ContDiff ℝ n (O σ) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O σ) 0‖ ≤ 1 := by
    have he : O σ = fun _ => σ := funext (cirStationaryVerticalBochnerTestScore_priceShift hν hr j heavy hT)
    rw [he]
    refine ⟨contDiff_const,fun k _ => ?_⟩
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact norm_cirStationaryVerticalBochnerTestScore_le (rate := rate) hν j hT heavy
    | succ k => simp [iteratedDeriv_const]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨hA'.1,fun k hk => (hA'.2 k hk).trans (by dsimp only [M]; linarith)⟩
  · exact ⟨hD'.1,fun k hk => (hD'.2 k hk).trans (by dsimp only [M]; linarith)⟩
  · exact ⟨hC'.1,fun k hk => (hC'.2 k hk).trans (by dsimp only [M]; linarith)⟩
  · exact ⟨hL'.1,fun k hk => (hL'.2 k hk).trans (by dsimp only [M]; linarith)⟩
  · exact ⟨hσ'.1,fun k hk => (hσ'.2 k hk).trans (by dsimp only [M]; linarith)⟩
  · exact ⟨hQ'.1,fun k hk => (hQ'.2 k hk).trans (by dsimp only [M]; linarith)⟩

end DufetelleMath.MathematicalFinance
