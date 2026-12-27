/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianTestScoreJet

/-! Strong translated orbits of the compensated physical test score. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical test score has uniformly bounded strong price derivatives
in both Bochner coefficient bands. -/
theorem exists_cirCompensatedGaussian_testScorePath_orbits {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ν rate a T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ha : 0 ≤ a)
      (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
        let B := cirGaussianCompensatedTestScorePath (T := T) ha hb j
        let u := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j B)
        let orb := fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy
          (volume.restrict (Ioc 0 T)) d u
        ContDiff ℝ n orb ∧ ∀ k ≤ n, ‖iteratedDeriv k orb 0‖ ≤ M := by
  obtain ⟨M,hM,K,hK,hJet⟩ := exists_cirCompensatedGaussian_testScorePathJet hb n
  refine ⟨M,hM,?_⟩
  intro ν rate a T hν hr ha hT j heavy B u orb
  obtain ⟨W,hW,hBound,hD,hD',hLip⟩ := hJet (T := T) ha j
  obtain ⟨hOrbit,hDer⟩ := cirBochnerBoundedPriceCoefficientPath_priceJet hν hr j heavy hT W n
    hBound K hK hD hD' hLip
  exact ⟨by simpa only [orb,u,B,hW] using hOrbit,fun k hk => by
    simpa only [orb,u,B,hW] using (hDer k hk).2⟩

/-- The signed operator score has the same strong price-orbit budget as the paper's test correction. -/
theorem exists_cirCompensatedGaussian_operatorScorePath_orbits {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ν rate a T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ha : 0 ≤ a)
      (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
        let B := cirGaussianCompensatedOperatorPriceScorePath (T := T) ha hb j
        let u := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j B)
        let orb := fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy
          (volume.restrict (Ioc 0 T)) d u
        ContDiff ℝ n orb ∧ ∀ k ≤ n, ‖iteratedDeriv k orb 0‖ ≤ M := by
  obtain ⟨M,hM,K,hK,hJet⟩ := exists_cirCompensatedGaussian_testScorePathJet hb n
  refine ⟨M,hM,?_⟩
  intro ν rate a T hν hr ha hT j heavy B u orb
  obtain ⟨W,hW,hBound,hD,hD',hLip⟩ := hJet (T := T) ha j
  let Z (k : ℕ) := -W k
  have hZ : Z 0 = B := congrArg Neg.neg hW
  have hBoundZ (k : ℕ) (hk : k ≤ n) : ‖Z k‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro t
    apply (BoundedContinuousFunction.norm_le hM).mpr
    intro x
    change ‖-W k t x‖ ≤ M
    rw [norm_neg]
    exact ((W k t).norm_coe_le_norm x).trans ((ContinuousMap.norm_coe_le_norm (W k) t).trans (hBound k hk))
  have hDz (k : ℕ) (hk : k ≤ n) (t : Icc (0 : ℝ) T) : Differentiable ℝ (Z k t : ℝ → ℝ) :=
    (hD k hk t).neg
  have hDz' (k : ℕ) (hk : k ≤ n) (t : Icc (0 : ℝ) T) (x : ℝ) :
      Z (k+1) t x = deriv (Z k t : ℝ → ℝ) x := by
    change -W (k+1) t x = deriv (fun y => -W k t y) x
    have he := ((hD k hk t x).hasDerivAt).neg
    exact (congrArg Neg.neg (hD' k hk t x)).trans he.deriv.symm
  have hLipZ (k : ℕ) (hk : k ≤ n) (t : Icc (0 : ℝ) T) (x y : ℝ) :
      ‖Z (k+1) t x-Z (k+1) t y‖ ≤ K k*|x-y| := by
    change ‖-W (k+1) t x - -W (k+1) t y‖ ≤ _
    rw [show -W (k+1) t x - -W (k+1) t y = -(W (k+1) t x-W (k+1) t y) by ring,norm_neg]
    exact hLip k hk t x y
  obtain ⟨hOrbit,hDer⟩ := cirBochnerBoundedPriceCoefficientPath_priceJet hν hr j heavy hT Z n
    hBoundZ K hK hDz hDz' hLipZ
  exact ⟨by simpa only [orb,u,hZ] using hOrbit,fun k hk => by
    simpa only [orb,u,hZ] using (hDer k hk).2⟩

end DufetelleMath.MathematicalFinance
