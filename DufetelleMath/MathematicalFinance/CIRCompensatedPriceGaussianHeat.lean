/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianRadiusDerivative
import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianShift

/-! The compensated Gaussian price profile solves the scalar heat equation with drift. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

private theorem exists_cirStationaryPriceDensity_absoluteDerivBound {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ B : ℝ, ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (cirStationaryPriceDensity b) x‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := exists_cirStationaryPriceDensity_relativeDerivBound hb n
  let z := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  refine ⟨C*z,fun k hk x => (h k hk x).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  change z*Real.exp (-b*Real.sqrt (1+x^2)) ≤ z
  have he : -b*Real.sqrt (1+x^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr he) hz).trans_eq (mul_one z)

/-- The compensated variance derivative of any price jet is half the sum of the next two price jets. -/
theorem hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet {b v : ℝ} (hb : 1 ≤ b)
    (hv : 0 < v) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv k (cirGaussianCompensatedPriceDensity b s.toNNReal) x)
      ((iteratedDeriv (k+1) (cirGaussianCompensatedPriceDensity b v.toNNReal) x+
        iteratedDeriv (k+2) (cirGaussianCompensatedPriceDensity b v.toNNReal) x)/2) v := by
  let q := cirStationaryPriceDensity b
  let Q (s : ℝ) := cirGaussianCompensatedPriceDensity b s.toNNReal
  let A (j : ℕ) (r : ℝ) := ∫ z, iteratedDeriv j q (x+r^2/2+r*z) ∂gaussianReal 0 1
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.2 hv
  obtain ⟨B,hB⟩ := exists_cirStationaryPriceDensity_absoluteDerivBound hb (k+2)
  have hqC := contDiff_cirStationaryPriceDensity b
  have hC (j : ℕ) : Continuous (iteratedDeriv j q) := hqC.continuous_iteratedDeriv j (by simp)
  have hD (j : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv j q) (iteratedDeriv (j+1) q z) z := by
    rw [iteratedDeriv_succ]
    exact ((hqC.differentiable_iteratedDeriv j (by simp)) z).hasDerivAt
  have hV : HasDerivAt (A k) (r*(A (k+1) r+A (k+2) r)) r :=
    cirCompensatedGaussianAverage_hasDerivAt_radius (hD k) (hD (k+1)) (hC (k+2))
      (hB k (by omega)) (hB (k+1) (by omega)) (hB (k+2) le_rfl) x r
  have hRaw := hV.comp v (Real.hasDerivAt_sqrt hv.ne')
  have hComp : HasDerivAt (fun w => A k (Real.sqrt w)) ((A (k+1) r+A (k+2) r)/2) v := by
    change HasDerivAt (fun w => A k (Real.sqrt w))
      (r*(A (k+1) r+A (k+2) r)*(1/(2*r))) v at hRaw
    have he : r*(A (k+1) r+A (k+2) r)*(1/(2*r)) = (A (k+1) r+A (k+2) r)/2 := by
      field_simp [hr.ne']
    exact he ▸ hRaw
  have hRep (j : ℕ) (w : ℝ) (hw : 0 ≤ w) : iteratedDeriv j (Q w) x = A j (Real.sqrt w) := by
    obtain ⟨_,_,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb j
    have hQ := ((h (gaussianReal ((w.toNNReal : ℝ)/2) w.toNNReal)).2 j le_rfl x).1
    have hi := integral_cirCompensatedGaussian_eq (hC j) w.toNNReal x
    change iteratedDeriv j (Q w) x = _ at hQ
    rw [Real.coe_toNNReal _ hw] at hi hQ
    refine hQ.trans (hi.trans (integral_congr_ae (ae_of_all _ (fun z => ?_))))
    change iteratedDeriv j q (x+w/2+Real.sqrt w*z) =
      iteratedDeriv j q (x+(Real.sqrt w)^2/2+Real.sqrt w*z)
    rw [Real.sq_sqrt hw]
  have hn : ∀ᶠ w in 𝓝 v, w ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hv
  have hEvent : (fun w => iteratedDeriv k (Q w) x) =ᶠ[𝓝 v] (fun w => A k (Real.sqrt w)) :=
    hn.mono fun w hw => hRep k w (le_of_lt hw)
  have h := hComp.congr_of_eventuallyEq hEvent
  rw [← hRep (k+1) v hv.le, ← hRep (k+2) v hv.le] at h
  exact h

end DufetelleMath.MathematicalFinance
