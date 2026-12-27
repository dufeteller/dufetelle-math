/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.DiscountedTest

/-!
# Nonpositive drift of the concave truncations of the discounted potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

open LSV.Interval (Profile UpperCut primitive plateauTest)

open LSV.Interval (cutoff cutoff_antitone primitive_bounds primitive_deriv)
open ProbabilityTheory LSV.Interval.Clock


theorem Potential.discounted_profile (P : Potential d) (n : ℕ) :
    ∃ J : BarrierTest d,
      (∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, J.u (t,y) =
        primitive n (P.discounted (t,y)) - primitive n (n+1)) ∧
      ∀ w ∈ d.domain, J.rate w ≤ 0 := by
  obtain ⟨J,hJ⟩ := discounted_realization (plateauTest n) P
  refine ⟨J,fun t ht y hy => (hJ t ht y hy).1,fun w hw => ?_⟩
  obtain ⟨_,ht,hy,he⟩ := hJ w.1 hw.1 w.2.2 hw.2
  unfold BarrierTest.rate Potential.ty
  rw [ht,hy,he]
  let z := (w.1,w.2.2)
  have hc : 0 ≤ cutoff n (P.discounted z) := Real.smoothTransition.nonneg _
  have hn : deriv (cutoff n) (P.discounted z) ≤ 0 := (cutoff_antitone n).deriv_nonpos
  have ha := mul_nonpos_of_nonpos_of_nonneg hn
    (mul_nonneg (sq_nonneg (d.eta w)) (sq_nonneg (P.discountedY z)))
  have hb : P.Ut z+d.b w*P.Uy z+d.eta w^2/2*P.Uyy z-P.C*P.U z ≤ 0 := by
    have hh := P.drift w.1 hw.1 w.2.1 w.2.2 hw.2
    have hr := (P.lower _ hw.1 _ hw.2).trans (P.upper _ hw.1 _ hw.2)
    unfold z
    linarith
  have hu := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (exp_pos (-P.C*w.1)).le) hb
  simp only [plateauTest,discountedT,discountedY,discountedYY]
  unfold discountedY at ha
  dsimp only [z] at ha hu
  linarith only [ha,hu]

theorem primitive_eventually {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ n : ℕ in atTop, primitive n s = s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hn
  have he : EqOn (cutoff n) (fun _ => (1 : ℝ)) (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    exact fun _ hx => Real.smoothTransition.one_of_one_le (by linarith [hx.2])
  rw [primitive,intervalIntegral.integral_congr he,intervalIntegral.integral_const]
  simp

end
end LSV.Calibration.V5
