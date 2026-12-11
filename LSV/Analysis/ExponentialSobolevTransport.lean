import LSV.SmoothDivergence
import LSV.LocalWeakComposition
import LSV.RootTimeBudgets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DufetelleMath.Analysis.ExponentialSobolevTransport

/-! Sobolev transport under exponentiation of the second planar coordinate. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace LSV
noncomputable section

def expRoot {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (z : α×ℝ) : ℝ :=
  if 0 < z.2 then z.2^(-(1/r))*f (z.1, Real.log z.2) else 0

theorem expRoot_measurable
    {α : Type*} [MeasurableSpace α] (r : ℝ) (f : α×ℝ→ℝ) (hf : Measurable f) :
    Measurable (expRoot r f) := by
  exact DufetelleMath.Analysis.expRoot_measurable r f hf

theorem expRoot_nonpos {α : Type*} (r : ℝ) (f : α×ℝ→ℝ) (a : α) (y : ℝ)
    (hy : y ≤ 0) : expRoot r f (a,y) = 0 := by
  exact DufetelleMath.Analysis.expRoot_nonpos r f a y hy

theorem expRoot_lp
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (r : ℝ) (hr : 0 < r) (f : α×ℝ→ℝ) (hm : Measurable f)
    (hi : MemLp f (ENNReal.ofReal r) (μ.prod volume)) :
    MemLp (expRoot r f) (ENNReal.ofReal r) (μ.prod volume) := by
  exact DufetelleMath.Analysis.expRoot_lp μ r hr f hm hi

def logPhysicalRootY (r : ℝ) (h Y : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  Real.exp (-z.2)*(Y z-(1/r)*h z)

/-- The extension by zero has no boundary measure, since H/y is locally
integrable and dominates the differentiated cutoff on its transition strip. -/
theorem extend_positive_weak_derivative (r : ℝ) (hr : 1 < r)
    (H G : ℝ×ℝ→ℝ) (hm : Measurable H)
    (hH : MemLp H (ENNReal.ofReal r) volume) (hG : MemLp G (ENNReal.ofReal r) volume)
    (hBorder : MemLp (fun z => H z/z.2) (ENNReal.ofReal r) volume)
    (h0 : ∀ z, z.2 ≤ 0 → H z = 0) (hG0 : ∀ z, z.2 ≤ 0 → G z = 0)
    (v : ℝ×ℝ) (hw : ∀ (φ : smoothCompactTests) (ε : ℝ), 0 < ε →
      (∀ z : ℝ×ℝ, z.2 < ε → φ z = 0) →
      (∫ z,G z*φ z) = -(∫ z,H z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative H G v := by
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal hr.le
  exact DufetelleMath.Analysis.extend_positive_weak_derivative H G hm
    (hH.locallyIntegrable hp) (hG.locallyIntegrable hp) (hBorder.locallyIntegrable hp) h0 hG0 v hw

/-- The exponential coordinate carries both weak spatial derivatives
of a root to the physical half-plane. The physical Lᵖ bounds and the
boundary weight H/y allow the same identities after extension by zero. -/
theorem exp_root_weak_derivatives (r : ℝ) (hr : 1 < r) (h X Y : ℝ×ℝ→ℝ)
    (hh : Measurable h) (hX : Measurable X) (hY : Measurable Y)
    (hwX : HasWeakDirectionalDerivative h X (1,0))
    (hwY : HasWeakDirectionalDerivative h Y (0,1))
    (hH : MemLp (expRoot r h) (ENNReal.ofReal r) volume)
    (hGX : MemLp (expRoot r X) (ENNReal.ofReal r) volume)
    (hGY : MemLp (expRoot r (logPhysicalRootY r h Y)) (ENNReal.ofReal r) volume)
    (hBorder : MemLp (fun z => expRoot r h z/z.2) (ENNReal.ofReal r) volume) :
    HasWeakDirectionalDerivative (expRoot r h) (expRoot r X) (1,0) ∧
      HasWeakDirectionalDerivative (expRoot r h) (expRoot r (logPhysicalRootY r h Y)) (0,1) := by
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal hr.le
  exact DufetelleMath.Analysis.exp_root_weak_derivatives r h X Y hh hX hY hwX hwY
    (hH.locallyIntegrable hp) (hGX.locallyIntegrable hp) (hGY.locallyIntegrable hp)
    (hBorder.locallyIntegrable hp)

end
end LSV
