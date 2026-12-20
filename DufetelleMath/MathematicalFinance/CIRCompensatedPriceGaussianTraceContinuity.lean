import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianRelativeRatios
import Foundations.MeasureTheory.NonnegativeL1Convergence

/-! Stability of the compensated Gaussian price density, with its spot weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- Convergence of the variance parameter gives convergence of the compensated price laws
in L¹, also after weighting by the spot. In particular both conclusions hold at the initial trace. -/
theorem tendsto_cirGaussianCompensatedPriceDensity_L1 {b v : ℝ} (hb : 1 < b)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ x, |cirGaussianCompensatedPriceDensity b (u n).toNNReal x-
      cirGaussianCompensatedPriceDensity b v.toNNReal x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, Real.exp x*|cirGaussianCompensatedPriceDensity b (u n).toNNReal x-
      cirGaussianCompensatedPriceDensity b v.toNNReal x|) atTop (𝓝 0) := by
  let Q (w : ℝ) := cirGaussianCompensatedPriceDensity b w.toNNReal
  let S (w x : ℝ) := Real.exp x*Q w x
  have hN (w : ℝ) := cirConvolvedStationaryPriceDensity_normalized hb.le
    (gaussianReal ((w.toNNReal : ℝ)/2) w.toNNReal)
  have hLaw (w : ℝ) := cirGaussianCompensatedPriceDensity_law hb w.toNNReal
  have hQ (w : ℝ) (x : ℝ) : 0 ≤ Q w x := ((hLaw w).1 x).le
  have hPoint (x : ℝ) : Tendsto (fun n => Q (u n) x) atTop (𝓝 (Q v x)) := by
    have h := continuous_cirGaussianCompensatedPriceDensity_varianceJet hb.le 0 x
    simp only [iteratedDeriv_zero] at h
    exact (h.continuousAt (x := v)).tendsto.comp hu
  have hMass (w : ℝ) : (∫ x, Q w x) = 1 := (hLaw w).2.1
  have hMassS (w : ℝ) : (∫ x, S w x) = ∫ x, Real.exp x*cirStationaryPriceDensity b x := (hLaw w).2.2.2
  constructor
  · apply LSV.nonnegative_L1_of_mass_convergence (fun n => Q (u n)) (Q v)
      (fun n => (hN (u n)).2.2.1) (hN v).2.2.1
      (fun n => ae_of_all _ (hQ (u n))) (ae_of_all _ (hQ v)) (ae_of_all _ hPoint)
    simp_rw [hMass]
    exact tendsto_const_nhds
  · have hS (w : ℝ) (x : ℝ) : 0 ≤ S w x := mul_nonneg (Real.exp_nonneg x) (hQ w x)
    have hPt (x : ℝ) : Tendsto (fun n => S (u n) x) atTop (𝓝 (S v x)) := (hPoint x).const_mul _
    have hL : Tendsto (fun n => ∫ x, S (u n) x) atTop (𝓝 (∫ x, S v x)) := by
      simp_rw [hMassS]
      exact tendsto_const_nhds
    have h := LSV.nonnegative_L1_of_mass_convergence (fun n => S (u n)) (S v)
      (fun n => (hLaw (u n)).2.2.1) (hLaw v).2.2.1
      (fun n => ae_of_all _ (hS (u n))) (ae_of_all _ (hS v)) (ae_of_all _ hPt) hL
    have he (n : ℕ) (x : ℝ) : |S (u n) x-S v x| = Real.exp x*|Q (u n) x-Q v x| := by
      rw [show S (u n) x-S v x = Real.exp x*(Q (u n) x-Q v x) by dsimp only [S]; ring,
        abs_mul,abs_of_nonneg (Real.exp_nonneg x)]
    simp_rw [he] at h
    exact h

end DufetelleMath.MathematicalFinance
