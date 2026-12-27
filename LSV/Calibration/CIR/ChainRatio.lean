/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainKernel

/-!
# Bounds on ratios of smoothed masses without differentiating the denominator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open scoped ContDiff
open V5 (bump_compact bump_support)
variable {k : ℝ → ℝ}


structure Ratio (a b : ℝ) (f g h : ℝ → ℝ) : Prop where
  mf : Measurable f
  mg : Measurable g
  fi : Integrable f
  gi : Integrable g
  gp : ∀ᵐ x, 0 < g x
  eq : ∀ᵐ x, f x = h x * g x
  hc : Continuous h
  range : ∀ x, h x ∈ Icc a b

def avg (δ : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  sample (scalarScaledBump δ) f y / sample (scalarScaledBump δ) g y

namespace Ratio
variable (H : Ratio a b f g h)
include H

theorem meas (δ : ℝ) : Measurable (avg δ f g) :=
  let hk := (scalarScaledBump_smooth δ).continuous.measurable
  (sample_meas hk H.mf).div (sample_meas hk H.mg)

theorem denom (hd : 0 < δ) (y : ℝ) : 0 < sample (scalarScaledBump δ) g y := by
  let k := scalarScaledBump δ
  have hn : ∀ z, 0 ≤ k (z-y) := fun z => scalarScaledBump_nonnegative δ hd _
  have hp : ∀ᵐ z, 0 ≤ k (z-y) * g z := H.gp.mono fun z hz => mul_nonneg (hn _) hz.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro he
  have hi := (product (scalarScaledBump_smooth δ).continuous (bump_compact hd) H.gi y).1
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he.symm
  have hw : (∫ z, k (z-y)) = ∫ _ : ℝ, (0:ℝ) := by
    apply integral_congr_ae
    filter_upwards [hz,H.gp] with z h1 h2
    exact (mul_eq_zero.mp h1).resolve_right h2.ne'
  rw [integral_sub_right_eq_self,show (∫ z, k z) = 1 from scalarScaledBump_mass δ hd,
    MeasureTheory.integral_zero] at hw
  exact one_ne_zero hw

theorem sandwich (hd : 0 < δ) (hy : ∀ z, |z-y| ≤ δ → h z ∈ Icc c d) :
    avg δ f g y ∈ Icc c d := by
  let k := scalarScaledBump δ
  have hk := (scalarScaledBump_smooth δ).continuous
  have hi := (product hk (bump_compact hd) H.fi y).1
  have hj := (product hk (bump_compact hd) H.gi y).1
  have hp := H.denom hd y
  have hs : ∀ᵐ z, k (z-y)*f z ∈ Icc (c*(k (z-y)*g z)) (d*(k (z-y)*g z)) := by
    filter_upwards [H.gp,H.eq] with z hz he
    by_cases hw : |z-y| ≤ δ
    · rw [he,mul_left_comm (k _) (h z)]
      have hq := mul_nonneg (scalarScaledBump_nonnegative δ hd (z-y)) hz.le
      exact ⟨mul_le_mul_of_nonneg_right (hy z hw).1 hq,
        mul_le_mul_of_nonneg_right (hy z hw).2 hq⟩
    simp [k,scalarScaledBump_zero δ hd _ (le_of_not_ge hw)]
  constructor
  · apply (le_div_iff₀ hp).mpr
    unfold sample
    rw [← integral_const_mul]
    exact integral_mono_ae (hj.const_mul _) hi (hs.mono fun _ hz => hz.1)
  apply (div_le_iff₀ hp).mpr
  unfold sample
  rw [← integral_const_mul]
  exact integral_mono_ae hi (hj.const_mul _) (hs.mono fun _ hz => hz.2)

theorem inside (hd : 0 < δ) (y : ℝ) : avg δ f g y ∈ Icc a b :=
  H.sandwich hd fun z _ => H.range z

theorem close (hd : 0 < δ) (hy : |x-y| ≤ δ)
    (hu : ∀ z, |z-x| ≤ 2*δ → |h z-h x| ≤ M) :
    |avg δ f g y-h x| ≤ M := by
  apply abs_sub_le_iff.mpr
  have he : avg δ f g y ∈ Icc (h x-M) (h x+M) := by
    apply H.sandwich hd
    intro z hz
    obtain ⟨h1,h2⟩ := abs_le.mp (hu z (by
      obtain ⟨_,_⟩ := abs_le.mp hz
      obtain ⟨_,_⟩ := abs_le.mp hy
      exact abs_le.mpr ⟨by linarith,by linarith⟩))
    exact ⟨by linarith,by linarith⟩
  exact ⟨by linarith [he.2],by linarith [he.1]⟩

end Ratio

end Chain

end
end LSV.Calibration.CIR
