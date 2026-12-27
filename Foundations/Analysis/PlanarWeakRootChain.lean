/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakDensityZeroSet
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Planar Weak Root Chain -/

open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section

/-- Distributional weak directional derivative, with local integrability
included so the testing identity is not a statement about nonintegrable
Bochner integrals. All compact smooth tests are used. -/
def HasWeakDirectionalDerivative (p D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) : Prop :=
  LocallyIntegrable p volume ∧ LocallyIntegrable D volume ∧
    ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z)

theorem memLp_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => |f x|^r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  apply (integrable_norm_rpow_iff hf (by simpa using hr)
    (by simp : ENNReal.ofReal r ≠ ⊤)).mp
  simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using hi

theorem locallyIntegrable_of_abs_rpow (f : (ℝ × ℝ) → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hf : AEStronglyMeasurable f volume) (hi : Integrable (fun z => |f z|^r) volume) :
    LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact integrable_of_abs_rpow f r hr hf.restrict hi.restrict

/-- The closed weak root chain holds for every exponent above one
for which the candidate gradient has the required integrable power. -/
theorem weak_density_root_chain_closed_of_integrable_gradient
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r)
    (hGr : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) v := by
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  obtain ⟨hroot,hchain⟩ := weak_density_root_chain_any_exponent p D hp hD hp0 hzero v hweak r hr hGr
  have hr0 : 0 < r := by linarith
  have hRm : AEStronglyMeasurable (fun z => (p z)^(1/r)) volume :=
    (hp.aemeasurable.pow_const (1/r)).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun z => rootGradient (1/r) (p z) (D z)) volume :=
    ((hp.aemeasurable.pow_const (1/r-1)).aestronglyMeasurable.const_mul (1/r)).mul hD.aestronglyMeasurable
  exact ⟨memLp_of_integrable_abs_rpow _ r hr0 hRm hroot,
    memLp_of_integrable_abs_rpow _ r hr0 hGm hGr,
    locallyIntegrable_of_abs_rpow _ r hr.le hRm hroot,
    locallyIntegrable_of_abs_rpow _ r hr.le hGm hGr,hchain⟩

end
end LSV
