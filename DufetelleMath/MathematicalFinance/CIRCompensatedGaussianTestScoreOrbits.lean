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

end DufetelleMath.MathematicalFinance
