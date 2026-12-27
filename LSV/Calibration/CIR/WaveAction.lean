/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveEquation

/-!
# An order-zero test for the distributional time derivative on a fixed interior box
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {φ : Field}


def times := Icc (1/4:ℝ) (3/4)
def prices := Icc (-1:ℝ) 1
def box := times ×ˢ prices
theorem compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

def dt (φ : Field) : Field := fun z => fderiv ℝ φ z (1,0)

structure Probe (φ : Field) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : tsupport φ ⊆ box
  left : ∀ x, φ (1/4,x) = 0
  right : ∀ x, φ (3/4,x) = 0
  bound : ∀ z, |φ z| ≤ 1

def action (q φ : Field) := ∫ z in box, q z * dt φ z

def OrderZero (q : Field) := ∃ B, ∀ φ, Probe φ → |action q φ| ≤ B

/-- On a compact subset of the open strip a locally finite signed measure
has two finite Jordan parts. The distributional identity must hold there. -/
def MeasureDerivative (q : Field) :=
  ∃ μ ν : Measure Pt, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    ∀ φ : Field, ContDiff ℝ ∞ φ → tsupport φ ⊆ box →
      -(∫ z, q z * dt φ z) = (∫ z, φ z ∂μ) - ∫ z, φ z ∂ν

theorem measure_order (h : MeasureDerivative f) : OrderZero f := by
  obtain ⟨μ,ν,hμ,hν,he⟩ := h
  refine ⟨μ.real univ + ν.real univ,fun φ hh => ?_⟩
  have hb (m : Measure Pt) [IsFiniteMeasure m] : |∫ z, φ z ∂m| ≤ m.real univ := by
    have hu := norm_integral_le_of_norm_le (integrable_const (μ := m) (1:ℝ))
      (f := φ) (ae_of_all _ fun z => hh.bound z)
    simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul,mul_one] using hu
  have ht := (tsupport_fderiv_apply_subset (f := φ) ℝ ((1:ℝ),0)).trans hh.support
  have h₀ : action f φ = ∫ z, f z * dt φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [show dt φ z = 0 from image_eq_zero_of_notMem_tsupport (mt (@ht z) hz),mul_zero]
  rw [h₀,← abs_neg,he _ hh.smooth hh.support]
  exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))

theorem Probe.dt_cont (h : Probe φ) : Continuous (dt φ) :=
  (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem has_dt {z : Pt} (h : ContDiffAt ℝ ∞ f z) :
    HasDerivAt (fun t => f (t,z.2)) (dt f z) z.1 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem swap (h : ContinuousOn f box) :
    (∫ z in box, f z) = ∫ x in prices, ∫ t in times, f (t,x) := by
  have hi := h.integrableOn_compact (μ := volume.prod volume) compact
  unfold box IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  change (∫ z, f z ∂(volume.prod volume).restrict (times ×ˢ prices)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm f hi

theorem base_cont : ContinuousOn base box :=
  fun z hz => (base_smooth ((by norm_num : (0:ℝ) ≤ 1/4).trans hz.1.1)).continuousAt.continuousWithinAt

theorem dt_cont : ContinuousOn (dt base) box :=
  fun z hz => by
    have hh : ContDiffAt ℝ ∞ (fderiv ℝ base) z :=
      (base_smooth ((by norm_num : (0:ℝ) ≤ 1/4).trans hz.1.1)).fderiv_right (by simp)
    exact (hh.clm_apply (contDiffAt_const (c := ((1:ℝ),0)))).continuousAt.continuousWithinAt

end Wave
end
end LSV.Calibration.CIR
