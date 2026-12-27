/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingEntropy

/-!
# A smooth local test for the discontinuity of the joint evolution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


open scoped ContDiff

def testX (x : ℝ) := cut (1024*x)
def testY (y : ℝ) := cut (2*(y-1))

theorem testX_smooth : ContDiff ℝ ∞ testX :=
  Wave.cut_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => 1024*x) by fun_prop)
theorem testY_smooth : ContDiff ℝ ∞ testY :=
  Wave.cut_smooth.comp (show ContDiff ℝ ∞ (fun y : ℝ => 2*(y-1)) by fun_prop)

theorem testX_support (hx : testX x ≠ 0) : |x| ≤ 1/1024 := by
  have hh := abs_le.mpr (Wave.cut_support (subset_tsupport _ (show cut (1024*x) ≠ 0 from hx)))
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 1024 by norm_num)] at hh
  linarith

theorem testY_support (hy : testY y ≠ 0) : y ∈ Icc (1/2:ℝ) (3/2) := by
  have hh := Wave.cut_support (subset_tsupport _ (show cut (2*(y-1)) ≠ 0 from hy))
  constructor <;> linarith [hh.1,hh.2]

def test : smoothCompactTests :=
  ⟨fun z => testX z.1 * testY z.2,
    (testX_smooth.comp contDiff_fst).mul (testY_smooth.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (Icc (-1/1024:ℝ) (1/1024) ×ˢ Icc (1/2:ℝ) (3/2)) from
        isCompact_Icc.prod isCompact_Icc) (fun z hz => by
          have hh := abs_le.mp (testX_support (x := z.1) (fun he => hz (by simp [he])))
          exact ⟨⟨by linarith [hh.1],hh.2⟩,testY_support (fun he => hz (by simp [he]))⟩)⟩

def observable (ν t : ℝ) (f : smoothCompactTests) :=
  ∫ z, joint ν t z * f z ∂volume.prod ray

def normal (ν : ℝ) := ∫ y, gamma ν y * testY y ∂ray
def reference (ν t : ℝ) := (∫ x, base (t,x)*testX x) * normal ν

theorem normal_integrable (h : 0 < ν) : Integrable (fun y => gamma ν y*testY y) ray := by
  refine (Layer.mass h).1.norm.mono'
    (by have := testY_smooth.continuous.measurable; unfold Layer.gamma; fun_prop) ?_
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs (testY _),testY,abs_of_nonneg (cut_range _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (cut_range _).2

theorem normal_pos (h : 0 < ν) : 0 < normal ν := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun y => gamma ν y*testY y) (s := Ioi (0:ℝ))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy =>
      mul_nonneg (gamma_pos h hy).le (cut_range _).1)) (normal_integrable h)).mpr
  have hp : 0 < volume (Ioo (3/4:ℝ) (5/4)) := by rw [Real.volume_Ioo]; norm_num
  apply hp.trans_le
  apply measure_mono
  intro y hy
  have hh : testY y = 1 := Wave.cut_one (abs_le.mpr
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have he : 0 < y := by linarith [hy.1]
  have hu : y ∈ Function.support (fun y => gamma ν y*testY y) :=
    (mul_pos (gamma_pos h he) (show 0 < testY y by rw [hh]; exact one_pos)).ne'
  exact ⟨hu,he⟩

theorem price_test (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => base (t,x)*testX x) ∧ 0 < ∫ x, base (t,x)*testX x := by
  have hc : Continuous (fun x => base (t,x)) := continuous_iff_continuousAt.mpr fun x =>
    (Wave.base_smooth (z := (t,x)) ht.1).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have he : Continuous (fun x => base (t,x)*testX x) := hc.mul testX_smooth.continuous
  have hi : Integrable (fun x => base (t,x)*testX x) := by
    refine (gaussian_prob ht).1.norm.mono' he.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (testX _),testX,abs_of_nonneg (cut_range _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cut_range _).2
  exact ⟨hi,integral_pos_of_integrable_nonneg_nonzero (x := 0) he hi
    (fun x => mul_nonneg (base_pos ht.1 _).le (cut_range _).1)
    (mul_pos (base_pos ht.1 _) (by rw [testX,Wave.cut_one (by norm_num)]; exact one_pos)).ne'⟩

theorem reference_cont (ν : ℝ) : ContinuousOn (reference ν) (Icc (0:ℝ) 1) := by
  let f : BoundedContinuousFunction ℝ ℝ := ⟨⟨testX,testX_smooth.continuous⟩,1,fun x y => by
    have hh (z : ℝ) : testX z ∈ Icc (0:ℝ) 1 := cut_range _
    change dist (testX x) (testX y) ≤ 1
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hh x).1,(hh x).2,(hh y).1,(hh y).2]⟩
  obtain ⟨Q,hQ,hq⟩ := Wave.reference
  have hh := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hQ.1).mul
    (continuous_const (y := normal ν))
  apply hh.continuousOn.congr
  intro t ht
  exact congrArg (· * normal ν) ((hq t ht).integral testX).symm

end Coupling

end
end LSV.Calibration.CIR
