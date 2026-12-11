import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Basic
import DufetelleMath.Analysis.IntervalPrimitiveProduct

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_integrated_equation_absolutelyContinuous
    (m g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s) :
    AbsolutelyContinuousOnInterval m 0 T := by
  apply DufetelleMath.Analysis.integrated_equation_absolutelyContinuous hg
  simpa only [uIcc_of_le hT] using hm

/-- A temporal product identity from integrated equations with merely L1
right-hand sides. Absolute continuity is a conclusion of the primitive
representation, not an added differentiability hypothesis. -/
theorem scalar_integrated_product_identity
    (m n g h : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hh : IntervalIntegrable h volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s)
    (hn : ∀ t ∈ Icc 0 T, n t = n 0 + ∫ s in 0..t, h s) :
    m T*n T-m 0*n 0 = ∫ t in 0..T, g t*n t+m t*h t := by
  apply DufetelleMath.Analysis.integrated_product_identity hg hh
  · simpa only [uIcc_of_le hT] using hm
  · simpa only [uIcc_of_le hT] using hn

theorem scalar_integrated_square_identity
    (m g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s) :
    m T^2-m 0^2 = ∫ t in 0..T, 2*m t*g t := by
  apply DufetelleMath.Analysis.integrated_square_identity hg
  simpa only [uIcc_of_le hT] using hm

end
end LSV
