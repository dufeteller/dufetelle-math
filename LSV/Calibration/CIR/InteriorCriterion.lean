/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDissipation

/-!
# An absolute continuity criterion from an integrated quadratic bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)


variable {m ν : Measure Point} [IsFiniteMeasure m] [IsFiniteMeasure ν] {F G : Point → ℝ}

theorem testing (hi : Integrable F m) (hg : Integrable G m)
    (hl : ∀ᵐ z ∂m, F z^2 ≤ G z) {E : Set Point} (hE : MeasurableSet E) (a : ℝ) :
    2*a*(∫ z in E, F z ∂m) ≤ (∫ z, G z ∂m) + a^2*m.real E := by
  have h₁ : Integrable (E.indicator (1 : Point → ℝ)) m :=
    (integrable_const (1:ℝ)).indicator hE
  rw [← integral_indicator hE,← integral_const_mul,← integral_indicator_one hE,
    ← integral_const_mul,← integral_add hg (h₁.const_mul _)]
  refine integral_mono_ae ((hi.indicator hE).const_mul _)
    (hg.add (h₁.const_mul _)) ?_
  filter_upwards [hl] with z hz
  by_cases he : z ∈ E
  · simp only [indicator_of_mem he,Pi.one_apply,mul_one]
    nlinarith [sq_nonneg (F z-a)]
  simp only [indicator_of_notMem he,mul_zero,add_zero]
  exact (sq_nonneg _).trans hz

def Lower (ν m : Measure Point) (f : ℕ → Point → ℝ) :=
  ∀ C O : Set Point, IsCompact C → IsOpen O → C ⊆ O →
    ∀ᶠ n in atTop, ν.real C ≤ ∫ z in O, f n z ∂m

theorem ac_of_bound {f g : ℕ → Point → ℝ} (hi : ∀ n, Integrable (f n) m)
    (hg : ∀ n, Integrable (g n) m) (hl : ∀ n, ∀ᵐ z ∂m, f n z^2 ≤ g n z)
    (hb : ∀ n, (∫ z, g n z ∂m) ≤ K) (h : Lower ν m f) :
    ν ≪ m := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hz => ?_
  by_contra hn
  obtain ⟨C,hC,hc,hp⟩ := hE.exists_lt_isCompact_of_ne_top
    (measure_ne_top ν E) (pos_iff_ne_zero.mpr hn)
  have he : 0 < ν.real C := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let a := (|K|+1)/ν.real C
  have ha : 0 < a := by unfold a; positivity
  have h₀ : m C < ENNReal.ofReal (1/a^2) := by
    rw [measure_mono_null hC hz]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨O,ho,ho',h₁⟩ := C.exists_isOpen_lt_of_lt _ h₀
  have hs : m.real O < 1/a^2 := by
    rw [measureReal_def,← ENNReal.toReal_ofReal (show 0 ≤ 1/a^2 by positivity)]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h₁
  obtain ⟨n,h₂⟩ := (h C O hc ho' ho).exists
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*a by positivity)).trans
    (testing (hi n) (hg n) (hl n) ho'.measurableSet a)
  have h₄ : a*ν.real C = |K|+1 := div_mul_cancel₀ _ he.ne'
  linarith only [h₃,h₄,(lt_div_iff₀' (by positivity : 0 < a^2)).mp hs,hb n,
    le_abs_self K,abs_nonneg K]

end InteriorDensity


end
end LSV.Calibration.CIR
