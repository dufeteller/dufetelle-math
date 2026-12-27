/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainOscillation

/-!
# Local energy averages for the derivative of the test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {A : ℝ → ℝ → ℝ} {C : ℝ} {s E : ℝ → ℝ}


def box (K : ℝ) := Icc (-(K+1)) (K+1)
def line (K : ℝ) := volume.restrict (box K)
instance (K : ℝ) : IsFiniteMeasure (line K) := by unfold line box; infer_instance

def near (E : ℝ → ℝ) (δ x : ℝ) := ∫ z, if |z-x| ≤ 2*δ then E z else 0

theorem near_nonneg (hp : ∀ z, 0 ≤ E z) (δ x : ℝ) : 0 ≤ near E δ x :=
  integral_nonneg fun _ => ite_nonneg (hp _) le_rfl

theorem near_total (K : ℝ) (hd : 0 < δ) (hp : ∀ z, 0 ≤ E z) (hi : Integrable E) :
    Integrable (near E δ) (line K) ∧ (∫ x, near E δ x ∂line K) ≤ 4*δ*(∫ z, E z) := by
  let f := fun w : ℝ × ℝ => if |w.2-w.1| ≤ 2*δ then E w.2 else 0
  have hj : Integrable f ((line K).prod volume) := by
    have hh : Integrable (fun w : ℝ × ℝ => E w.2) ((line K).prod volume) := by
      simpa only [one_mul] using (integrable_const (μ := line K) (1:ℝ)).mul_prod hi
    exact hh.indicator (s := {w : ℝ × ℝ | |w.2-w.1| ≤ 2*δ})
      (measurableSet_le (by fun_prop) measurable_const)
  refine ⟨hj.integral_prod_left,?_⟩
  change (∫ x, ∫ z, f (x,z) ∂volume ∂line K) ≤ _
  rw [← integral_prod f hj,integral_prod_symm f hj,← integral_const_mul]
  apply integral_mono_ae hj.integral_prod_right (hi.const_mul _)
  apply ae_of_all
  intro z
  have he : (fun x => f (x,z)) = (Icc (z-2*δ) (z+2*δ)).indicator (fun _ => E z) := by
    funext x
    have he : |z-x| ≤ 2*δ ↔ x ∈ Icc (z-2*δ) (z+2*δ) := by
      rw [abs_le,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simp only [f,he,indicator]
  change (∫ x, f (x,z) ∂line K) ≤ _
  rw [he,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
  have hs : (line K).real (Icc (z-2*δ) (z+2*δ)) ≤ volume.real (Icc (z-2*δ) (z+2*δ)) :=
    ENNReal.toReal_mono (by simp) (Measure.restrict_le_self _)
  rw [volume_real_Icc,show z+2*δ-(z-2*δ)=4*δ by ring,max_eq_left (by positivity)] at hs
  exact mul_le_mul_of_nonneg_right hs (hp _)

/-- The density of the local energy can absorb any fixed multiplier constant. -/
structure Energy (K : ℝ) (h s E : ℝ → ℝ) : Prop where
  sc : ContinuousOn s (box K)
  sp : ∀ x ∈ box K, s x ∈ Ioc 0 1
  ep : ∀ z, 0 ≤ E z
  ei : Integrable E
  inc : ∀ x ∈ box K, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ z, |z-x| ≤ 2*δ →
    s x * |h z-h x|^2 ≤ 2*δ*near E δ x

theorem slope_square {w r z D : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) (hr : 0 ≤ r)
    (hd : 0 < δ) (hD : 0 < D)
    (hz : |z| ≤ D/δ*(δ+√(2*δ*r/w))) :
    w*z^2 ≤ 2*D^2*(1+2*r/δ) := by
  have hw0 := hw.1
  let q := √(2*δ*r/w)
  have he : q^2 = 2*δ*r/w := Real.sq_sqrt (by positivity)
  have hu : z^2 ≤ (D/δ)^2*(δ+q)^2 := by
    rw [← mul_pow,← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  calc
    _ ≤ w*((D/δ)^2*(2*(δ^2+q^2))) := by
      apply mul_le_mul_of_nonneg_left _ hw0.le
      exact hu.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ-q)]) (sq_nonneg _))
    _ = 2*D^2*(w+2*r/δ) := by rw [he]; field_simp
    _ ≤ _ := by gcongr; exact hw.2

end Chain

end
end LSV.Calibration.CIR
