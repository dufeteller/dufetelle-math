/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.RawTilt

/-!
# The correction term in the price integral

Both projections are differentiated using the same fixed reference law.
The lower bound for the quotient follows from the uniform inverse moment.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (testDx testDx_spec PriceBound)
open scoped ContDiff
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}

omit [Fintype ι] in
theorem scale_pos : 0 < A.scale := sq_pos_of_pos A.ht.1

def tiltedMean (g : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y, A.weight (A.input v x) y * g (x,y) ∂A.law (A.input v x)

def tiltedDx := A.tiltedMean v (testDx (spatial φ v A.scale)).val

def tiltedRate (D : Directions d) (x : ℝ) :=
  let z := spatial φ v A.scale
  A.tiltedMean v (A.rawCurvature z D) x -
    A.tiltedDx φ v x * A.tiltedMean v (D.rawSlope A.t z) x

include hφ in
theorem raw_mass_eq (x : ℝ) :
    A.rawMass (spatial φ v A.scale) x =
      A.relativePartition v x * A.mean d.normalized (A.input v x) := by
  rw [A.mean_law]
  refine Eq.trans ?_ (A.relative_average φ hφ v x (fun y => d.normalized (A.t,x,y)))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

include hφ hL in
theorem raw_mean_eq (B : Bounds P D) (g : ℝ × ℝ → ℝ) (x : ℝ) :
    A.rawMean (spatial φ v A.scale) g x =
      A.rawMass (spatial φ v A.scale) x * A.tiltedMean v g x := by
  rw [A.raw_mass_eq φ hφ,mul_assoc,tiltedMean,← integral_const_mul,
    ← A.relative_average φ hφ v x]
  have hp := A.denominator_pos hL B (A.input v x)
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  unfold weight Data.rawWeight
  dsimp only
  rw [← mul_assoc (A.mean _ _),mul_div_cancel₀ _ hp.ne']
  change d.normalized (A.t,x,y) * _ * g (x,y) =
    _ * (d.normalized (A.t,x,y) * g (x,y))
  ring

include hφ hL in
theorem raw_mass_lower (B : Bounds P D) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ A.rawMass (spatial φ v A.scale) x := by
  obtain ⟨K,hK,k⟩ := (A.inverse_regular hL B).bounded ‖v‖
  have hp : 0 < A.cap v := exp_pos _
  refine ⟨(A.cap v)⁻¹ * K⁻¹,by positivity,fun x => ?_⟩
  rw [A.raw_mass_eq φ hφ]
  have hM := A.denominator_pos hL B (A.input v x)
  refine mul_le_mul ?_ ?_ (by positivity) (A.relative_positive v x).le
  · rw [relativePartition,le_div_iff₀ (A.partition_pos 0 0),inv_mul_le_iff₀ hp]
    exact A.partition_lower v x
  · apply (inv_le_comm₀ hK hM).mpr
    exact (le_abs_self _).trans (k (A.input v x) le_rfl)

include hφ hL in
theorem tilted_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.tiltedDx φ v) (A.tiltedRate φ v D) := by
  let z := spatial φ v A.scale
  obtain ⟨c,hc,hl⟩ := A.raw_mass_lower φ hφ v hL B
  have hp (x : ℝ) : 0 < A.rawMass z x := hc.trans_le (hl x)
  have he (g : ℝ × ℝ → ℝ) (x : ℝ) :
      A.rawMean z g x = A.rawMass z x * A.tiltedMean v g x := A.raw_mean_eq φ hφ v hL B g x
  obtain ⟨hd,hn⟩ := A.raw_sections hL h z
  refine (hn.div hd hc hl).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · dsimp only
    rw [he,mul_div_cancel_left₀ _ (hp x).ne']
    rfl
  · dsimp only
    rw [he,he,he]
    change _ = A.tiltedMean v (A.rawCurvature z D) x -
      A.tiltedMean v (testDx z).val x * A.tiltedMean v (D.rawSlope A.t z) x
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

include hφ hL in
theorem shift_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.shift φ v) (A.shiftRate φ v D) :=
  (A.tilted_section φ hφ v hL h).sub (A.first_section φ hφ v)

theorem shift_compact : HasCompactSupport (A.shift φ v) := by
  let u := testDx (spatial φ v A.scale)
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image u.property.2 continuous_fst)
  intro x hx
  by_contra hn
  have he (y : ℝ) : u (x,y) = 0 := by
    by_contra h
    exact hn ⟨(x,y),subset_tsupport _ h,rfl⟩
  apply hx
  change (∫ y, A.weight (A.input v x) y * u (x,y) ∂A.law (A.input v x)) -
    (∫ y, u (x,y) ∂A.law (A.input v x)) = 0
  simp only [he,mul_zero,integral_zero,sub_zero]

end Stage
end
end LSV.Calibration.V5
