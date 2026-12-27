/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceMass
import LSV.Calibration.CIR.WeakSquare
import LSV.Calibration.CIR.RootPairing

/-!
# Strong convergence of root-weighted tests with a vanishing density floor
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p q f : Ω → ℝ} {M : ℝ}

theorem root_test (hi : Integrable p μ) (hn : ∀ᵐ z ∂μ, 0 ≤ p z)
    (hf : MemLp f 2 μ) (hb : ∀ z, |f z| ≤ M) (he : 0 ≤ ε) :
    MemLp (fun z => √(p z+ε)*f z) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    ((hi.aemeasurable.add_const ε).sqrt.aestronglyMeasurable.mul hf.aestronglyMeasurable)).mpr ?_
  have hi' := (hi.mul_const (M^2)).add (hf.integrable_sq.const_mul ε)
  refine hi'.mono' ?_ ?_
  · exact (((hi.aemeasurable.add_const ε).sqrt.aestronglyMeasurable.mul
      hf.aestronglyMeasurable).pow 2)
  filter_upwards [hn] with z hz
  have hh := sq_le_sq.mpr ((hb z).trans (le_abs_self M))
  rw [Real.norm_of_nonneg (sq_nonneg _),Pi.mul_apply,mul_pow,sq_sqrt (add_nonneg hz he),
    add_mul,Pi.add_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left hh hz) le_rfl

theorem test_distance (hi : Integrable p μ) (hj : Integrable q μ)
    (hp : ∀ᵐ z ∂μ, 0 ≤ p z) (hq : ∀ᵐ z ∂μ, 0 ≤ q z)
    (hf : MemLp f 2 μ) (hb : ∀ z, |f z| ≤ M) (he : 0 ≤ ε) :
    MemLp (fun z => √(p z+ε)*f z - √(q z)*f z) 2 μ ∧
    (∫ z, (√(p z+ε)*f z - √(q z)*f z)^2 ∂μ) ≤
      (∫ z, |p z-q z| ∂μ)*M^2 + ε*(∫ z, f z^2 ∂μ) := by
  have hu := root_test hj hq hf hb (le_refl 0)
  simp only [add_zero] at hu
  have hv := (root_test hi hp hf hb he).sub hu
  have ha : Integrable (fun z => |p z-q z| * M^2) μ := (hi.sub hj).abs.mul_const _
  have hc := hf.integrable_sq.const_mul ε
  refine ⟨hv,(integral_mono_ae hv.integrable_sq (ha.add hc) ?_).trans_eq ?_⟩
  · filter_upwards [hp,hq] with z hz hz'
    simp only [Pi.sub_apply,Pi.add_apply,← sub_mul,mul_pow]
    have hr := root_distance (add_nonneg hz he) hz'
    have hh : |p z+ε-q z| ≤ |p z-q z| + ε := by
      rw [add_sub_right_comm]
      simpa only [abs_of_nonneg he] using abs_add_le (p z-q z) ε
    refine (mul_le_mul_of_nonneg_right (hr.trans hh) (sq_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb z).trans (le_abs_self M)))
      (abs_nonneg _)) le_rfl
  simp only [Pi.add_apply,integral_add ha hc,integral_mul_const,integral_const_mul]

end Fisher

end
end LSV.Calibration.CIR
