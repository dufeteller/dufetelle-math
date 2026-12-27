/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalCenteredCoefficientMoments
import LSV.Classical.OriginalTimewiseMomentBudgets

/-! The inverse-variance input of Lemma 15.3 on the selected family. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LSV.OriginalLSVCoefficientValues

/-- All positive inverse-variance moments of the original approximation
have a uniform essential timewise bound on the actual recentered density.
The bound therefore applies unchanged to the subsequence used in Lemma 15.3. -/
theorem periodicEntropyFamily_inverse_variance_timewise
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n : ℕ, ∀ᵐ t ∂compactTimeMeasure d.T,
      (∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n (t,z)) *
        ENNReal.ofReal |(originalVarianceApproximation d.T n d.ell (t,z))⁻¹| ^ β ∂volume) ≤ B := by
  obtain ⟨B, _, hB⟩ :=
    d.classical_actual_primitive_weight_moments_timewise hT lam hlam μ₀ hi₀ 1 β hβ
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro n
  let F := d.periodicEntropyFamily hT lam hlam.le μ₀
  let S := F.systems n
  let L := F.limit n
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let ν := rectangleMeasure g.initial.Lx g.initial.Ly
  have hn : ∀ᵐ t ∂compactTimeMeasure g.T, ∀ᵐ z ∂ν, 0 ≤ L.density (t,z) :=
    Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  filter_upwards [hB n S L, hn] with t ⟨hi,hBt⟩ hPt
  let U := fun z : ℝ × ℝ => ENNReal.ofReal |d.centeredPrimitiveWeight 1 n (t,z)| ^ β
  have hU : Measurable U := ((continuous_abs.measurable.comp
    ((d.centeredPrimitiveWeight_measurable hT lam hlam.le μ₀ 1 n).comp
      (measurable_const.prodMk measurable_id))).ennreal_ofReal).pow_const β
  have hc : (g.initial.Lx/2,g.initial.Ly/2) = (driftTorusRadius n,driftTorusRadius n) := by
    change ((2 * driftTorusRadius n)/2,(2 * driftTorusRadius n)/2) = _
    congr 1 <;> ring
  have htrans (z : ℝ × ℝ) :
      d.centeredPrimitiveWeight 1 n (t,(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2)) =
        d.classicalPrimitiveWeight 1 n (t,z) := by
    have hz : (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) + (driftTorusRadius n,driftTorusRadius n) = z := by
      rw [← hc]
      ext <;> simp
    rw [centeredPrimitiveWeight, hz]
  have hEq : (fun z => ENNReal.ofReal (L.density (t,z)) * U (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2))
      =ᵐ[ν] (fun z => ENNReal.ofReal (L.density (t,z) * |d.classicalPrimitiveWeight 1 n (t,z)|^β)) := by
    filter_upwards [hPt] with z hz
    dsimp only [U]
    rw [htrans, ENNReal.ofReal_mul hz, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ]
  have hpos : ∀ᵐ z ∂ν, 0 ≤ L.density (t,z) * |d.classicalPrimitiveWeight 1 n (t,z)|^β :=
    hPt.mono (fun _ hz => mul_nonneg hz (Real.rpow_nonneg (abs_nonneg _) β))
  have hweighted := S.centeredDensity_lintegral L t U hU
  rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hi hpos] at hweighted
  have hrec (z : ℝ × ℝ) := (d.centeredPrimitiveWeight_identification n (t,z)).2.1
  simp only [U, hrec] at hweighted
  exact hweighted.trans_le (ENNReal.ofReal_le_ofReal hBt)

end LSV.OriginalLSVCoefficientValues
