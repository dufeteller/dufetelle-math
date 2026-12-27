/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Model
import LSV.Calibration.CIR.PriceParts

/-!
# Spatial regularity of the mixed coefficient under hypothesis (R)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Market
variable (D : Market)

def Spatial (K : ℝ≥0) : Prop :=
  ∀ s ∈ Icc 0 D.T, LipschitzWith K (fun x => D.ρ (s,x))

def mixedPrice (s x : ℝ) := D.ρ (s,x) * √(D.a (s,x))

def mixedLip (K : ℝ≥0) : ℝ≥0 :=
  ⟨√D.H.hi*K + (D.H.K:ℝ)/√D.H.lo, by positivity⟩

variable {K : ℝ≥0} {s : ℝ}

theorem mixedPrice_bound (hs : s ∈ Icc 0 D.T) (x : ℝ) : |D.mixedPrice s x| ≤ √D.H.hi := by
  rw [mixedPrice,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (sqrt_nonneg _) ((D.bound s hs x).trans D.strict.le)).trans
    (sqrt_le_sqrt (D.H.bounds s hs x).2)

theorem sqrt_bound (hs : s ∈ Icc 0 D.T) (x y : ℝ) :
    |√(D.a (s,x)) - √(D.a (s,y))| ≤ D.H.K/√D.H.lo * |x-y| := by
  have hx := D.H.bounds s hs x
  have hy := D.H.bounds s hs y
  have h₀ := D.H.positive
  rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos_of_pos h₀)]
  calc
    _ ≤ |√(D.a (s,x)) - √(D.a (s,y))| * (√(D.a (s,x)) + √(D.a (s,y))) :=
      mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hx.1).trans
        (le_add_of_nonneg_right (sqrt_nonneg _))) (abs_nonneg _)
    _ = |D.a (s,x) - D.a (s,y)| := by
      conv_rhs => rw [← sq_sqrt (h₀.le.trans hx.1),← sq_sqrt (h₀.le.trans hy.1),
        sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
      ring
    _ ≤ _ := by simpa only [Real.dist_eq] using (D.H.lip s hs).dist_le_mul x y

theorem mixedPrice_lipschitz (h : D.Spatial K) (hs : s ∈ Icc 0 D.T) :
    LipschitzWith (D.mixedLip K) (D.mixedPrice s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hr := (h s hs).dist_le_mul x y
  simp only [Real.dist_eq] at hr ⊢
  have h₁ := mul_le_mul hr (sqrt_le_sqrt (D.H.bounds s hs x).2)
    (sqrt_nonneg _) (by positivity)
  have h₂ := mul_le_of_le_one_left (abs_nonneg (√(D.a (s,x)) - √(D.a (s,y))))
    ((D.bound s hs y).trans D.strict.le)
  rw [show D.mixedPrice s x - D.mixedPrice s y =
      (D.ρ (s,x)-D.ρ (s,y))*√(D.a (s,x)) + D.ρ (s,y)*(√(D.a (s,x))-√(D.a (s,y))) by
    unfold mixedPrice; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  change _ ≤ (√D.H.hi*K + (D.H.K:ℝ)/√D.H.lo)*|x-y|
  linarith only [h₁,h₂,D.sqrt_bound hs x y]

theorem mixedPrice_section (h : D.Spatial K) (hs : s ∈ Icc 0 D.T) :
    Interval.SectionDerivative univ (D.mixedPrice s) (deriv (D.mixedPrice s)) := by
  have hl := D.mixedPrice_lipschitz h hs
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  rw [Measure.restrict_univ]
  exact hl.ae_differentiableAt_real.mono fun _ hx => hx.hasDerivAt

end Market

end
end LSV.Calibration.CIR
