/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceSections

/-!
# Differentiating the tilted price mean

The sole quotient to differentiate is the mean of z_x under the
variance tilt. The resulting section is compact in price even when
the variance itself has no compact support.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def tiltedMean (g : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y, d.weight A.t x (A.fibre v x).law y * g (x,y) ∂(A.fibre v x).law

def tiltedDx := A.tiltedMean v (testDx (potentialTest φ v A.scale)).val

def tiltedRate (D : Directions d) (x : ℝ) :=
  let z := potentialTest φ v A.scale
  A.tiltedMean v ((A.fibre 0 0).rawCurvature z D) x -
    A.tiltedDx φ v x * A.tiltedMean v (D.rawSlope A.t z) x

include hφ in
theorem raw_mass_eq (x : ℝ) :
    (A.fibre 0 0).rawMass (potentialTest φ v A.scale) x =
      A.relativePartition v x * d.mean A.t x (A.fibre v x).law := by
  refine Eq.trans ?_ (A.relative_average φ hφ v x (d.fibre A.t x))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

include hφ in
theorem raw_mean_eq (B : Bounds P D) (g : ℝ × ℝ → ℝ) (x : ℝ) :
    (A.fibre 0 0).rawMean (potentialTest φ v A.scale) g x =
      (A.fibre 0 0).rawMass (potentialTest φ v A.scale) x * A.tiltedMean v g x := by
  rw [A.raw_mass_eq φ hφ,mul_assoc,tiltedMean,← integral_const_mul,
    ← A.relative_average φ hφ v x]
  have hp : 0 < d.mean A.t x (A.fibre v x).law := ((A.fibre v x).calibrated B x).2.1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change d.V (A.t,x,y) * _ * g (x,y) = _ *
    (d.mean A.t x (A.fibre v x).law *
    (d.V (A.t,x,y) / d.mean A.t x (A.fibre v x).law * g (x,y)))
  rw [← mul_assoc (d.mean _ _ _),mul_div_cancel₀ _ hp.ne']
  ring

include hφ in
theorem tilted_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.tiltedDx φ v) (A.tiltedRate φ v D) := by
  let m := A.fibre 0 0
  let z := potentialTest φ v A.scale
  have hp (x : ℝ) : 0 < m.rawMass z x := by
    rw [show m.rawMass z x = _ from A.raw_mass_eq φ hφ v x]
    exact mul_pos (A.relative_positive v x) ((A.fibre v x).calibrated B x).2.1
  have he (g : ℝ × ℝ → ℝ) (x : ℝ) :
      m.rawMean z g x = m.rawMass z x * A.tiltedMean v g x := A.raw_mean_eq φ hφ v B g x
  refine (m.raw_quotient h z).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · dsimp only
    rw [he,mul_div_cancel_left₀ _ (hp x).ne']
    rfl
  · dsimp only
    rw [he,he,he]
    change _ = A.tiltedMean v (m.rawCurvature z D) x -
      A.tiltedMean v (testDx z).val x * A.tiltedMean v (D.rawSlope m.t z) x
    have := hp x
    field_simp

def shift (x : ℝ) := A.tiltedDx φ v x - A.firstMean φ v x

def shiftRate (D : Directions d) (x : ℝ) :=
  A.tiltedRate φ v D x - (A.secondMean φ v x - (A.firstMean φ v x)^2)

include hφ in
theorem first_section :
    SectionDerivative univ (A.firstMean φ v)
      (fun x => A.secondMean φ v x - (A.firstMean φ v x)^2) := by
  have he : A.firstMean φ v = fun x => deriv (A.deviation v) x / A.scale := by
    funext x
    rw [A.spatial_dx φ hφ,mul_div_cancel_left₀ _ A.scale_pos.ne']
  have hc : ContDiff ℝ 1 (deriv (A.deviation v)) :=
    ((A.spatial_test φ hφ v).1.of_le (show 1+1 ≤ (∞ : ℕ∞ω) by simp)).deriv'
  apply SectionDerivative.smooth_line
  · rw [he]
    exact hc.div_const _
  intro x
  have hh := ((hc.differentiable one_ne_zero x).hasDerivAt.div_const A.scale)
  rw [A.spatial_dxx φ hφ,mul_div_cancel_left₀ _ A.scale_pos.ne'] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))

include hφ in
theorem shift_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.shift φ v) (A.shiftRate φ v D) :=
  (A.tilted_section φ hφ v h).sub (A.first_section φ hφ v)

theorem shift_compact : HasCompactSupport (A.shift φ v) := by
  let u := testDx (potentialTest φ v A.scale)
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image u.property.2 continuous_fst)
  intro x hx
  by_contra hn
  have he (y : ℝ) : u (x,y) = 0 := by
    by_contra h
    exact hn ⟨(x,y),subset_tsupport _ h,rfl⟩
  apply hx
  change (∫ y, d.weight A.t x (A.fibre v x).law y * u (x,y) ∂(A.fibre v x).law) -
    (∫ y, u (x,y) ∂(A.fibre v x).law) = 0
  simp only [he,mul_zero,integral_zero,sub_zero]

end Family
end
end LSV.Interval
