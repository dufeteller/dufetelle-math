/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveOscillation

/-!
# The density perturbation and its temporal primitive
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

namespace Frequency
variable (F : Frequency)


def bump (x : ℝ) := small x
def bump₁ := deriv bump
def bump₂ := deriv bump₁

theorem smooth : ContDiff ℝ ∞ bump := small.contDiff
theorem smooth₁ : ContDiff ℝ ∞ bump₁ := (contDiff_infty_iff_deriv.mp smooth).2
theorem smooth₂ : ContDiff ℝ ∞ bump₂ := (contDiff_infty_iff_deriv.mp smooth₁).2

theorem support : tsupport bump ⊆ Icc (-2:ℝ) 2 := small_support
theorem support₁ : tsupport bump₁ ⊆ Icc (-2:ℝ) 2 := tsupport_deriv_subset.trans support
theorem support₂ : tsupport bump₂ ⊆ Icc (-2:ℝ) 2 := tsupport_deriv_subset.trans support₁

def speed (t : ℝ) := clock t ^ (F.m-1)

def seed (z : Pt) := F.length z.1 ^ 2 * F.wave cos z * bump z.2
def mass (z : Pt) :=
  F.wave cos z * (F.length z.1*(F.length z.1*(bump₂ z.2+bump₁ z.2))-bump z.2) -
  F.wave sin z * (F.length z.1*(2*bump₁ z.2+bump z.2))

def velocity (z : Pt) :=
  F.wave cos z * ((3*(F.m:ℝ)+F.b)*F.length z.1*F.speed z.1*bump z.2) +
  F.wave sin z * ((2*(F.m:ℝ)-1)*bump z.2 + F.m*F.speed z.1*(z.2*bump z.2))

theorem vanish (hx : 2 < |x|) : bump x = 0 ∧ bump₁ x = 0 ∧ bump₂ x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport fun h => hx.not_ge (abs_le.mpr (support h)),
    image_eq_zero_of_notMem_tsupport fun h => hx.not_ge (abs_le.mpr (support₁ h)),
    image_eq_zero_of_notMem_tsupport fun h => hx.not_ge (abs_le.mpr (support₂ h))⟩

theorem mass_inside : Inside F.mass := by
  intro t x hx
  obtain ⟨h,h₁,h₂⟩ := vanish hx
  simp [mass,h,h₁,h₂]

theorem velocity_inside : Inside F.velocity := by
  intro t x hx
  simp [velocity,(vanish hx).1]

theorem regular_length (s : ℝ) : Regular s (fun z => F.length z.1) :=
  Regular.time s _ ⟨1,one_pos.le,fun _ ht _ => (abs_of_nonneg (F.length_nonneg _)).le.trans
    (F.length_le ht.2)⟩

theorem regular_speed (s : ℝ) : Regular s (fun z => F.speed z.1) := by
  refine Regular.time s _ ⟨1,one_pos.le,fun t ht _ => ?_⟩
  have hh := clock_nonneg t
  change |clock t ^ (F.m-1)| ≤ 1
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ hh (clock_le ht.2)

theorem regular_mass (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) : Regular s F.mass := by
  have h := space_regular smooth support hs
  have h₁ := space_regular smooth₁ support₁ hs
  have h₂ := space_regular smooth₂ support₂ hs
  have hl := F.regular_length s
  exact ((F.cosine hs hd).mul ((hl.mul (hl.mul (h₂.add h₁))).sub h)).sub
    ((F.sine hs hd).mul (hl.mul (((Regular.const s 2).mul h₁).add h)))

theorem regular_velocity (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) : Regular s F.velocity := by
  have h := space_regular smooth support hs
  have hx : Regular s (space fun x => x*bump x) := by
    refine space_regular (r := 2) (contDiff_id.mul smooth) (closure_minimal ?_ isClosed_Icc) hs
    intro x h'
    exact support (subset_tsupport _ (fun hh => h' (by simp [hh])))
  have hl := F.regular_length s
  have hv := F.regular_speed s
  exact ((F.cosine hs hd).mul ((((Regular.const s _).mul hl).mul hv).mul h)).add
    ((F.sine hs hd).mul (((Regular.const s _).mul h).add
      (((Regular.const s _).mul hv).mul hx)))

end Frequency

end Wave
end
end LSV.Calibration.CIR
