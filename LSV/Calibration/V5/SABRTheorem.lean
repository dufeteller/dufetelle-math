/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SABRBounds

/-!
# Lognormal SABR. Weak and strong calibration for every constant correlation in the open unit interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace SABR

variable (H : Inputs) {m y : ℝ} (hm : 4 < m)


theorem bounds : ∃ B : Bounds (potential H hm) (directions H), B.betaMax = ↑(m/4) := by
  obtain ⟨h,hh,hh'⟩ := exists_between (show 1 < m/4 by linarith)
  let g := 1-|H.ρ|
  let J := (H.σ^2 + (2*H.ρ*H.σ)^2)/g
  let C := (H.σ^2)^h
  have hg : 0 < g := sub_pos.mpr H.hr
  have hs := H.hs
  have hc : 0 < C := by unfold C;positivity
  have hj : 0 < J := by unfold J;positivity
  have hu (w : Point) (hw : w ∈ (data H).domain) (z : ℝ) (hz : z ∈ (data H).I) :
      (|(data H).b w|+(data H).eta w^2)^h + J ≤
        (C+J)*((potential H hm).R (w.1,w.2.2)+(potential H hm).R (w.1,z)) := by
    have hy : 0 < w.2.2 := hw.2
    have hz' : 0 < z := hz
    change (|(0:ℝ)|+(H.σ*w.2.2)^2)^h + J ≤ (C+J)*(W m m w.2.2 + W m m z)
    rw [abs_zero,zero_add,mul_pow,mul_rpow (sq_nonneg _) (sq_nonneg _),
      ← rpow_two w.2.2,← rpow_mul hy.le,add_mul]
    have h₁ : 1 ≤ W m m w.2.2 := one hy
    have h₂ : 1 ≤ W m m z := one hz'
    exact add_le_add (mul_le_mul_of_nonneg_left ((power hy (by linarith : -m ≤ 2*h)
      (by linarith)).trans (le_add_of_nonneg_right (by linarith))) hc.le)
      (le_mul_of_one_le_right hj.le (by linarith))
  refine ⟨⟨h,↑(m/4),hh,WithTop.coe_lt_coe.mpr hh',C+J,by positivity,
    fun w hw z hz => (le_add_of_nonneg_right hj.le).trans (hu w hw z hz),?_,
    fun _ hb hb' => powers H hm hb (WithTop.coe_lt_coe.mp hb')⟩,rfl⟩
  have hd : MeasurableSet (data H).domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) (data H).isOpen.measurableSet)
  filter_upwards [ae_restrict_mem hd] with w hw z hz
  rw [drift H w hw,mixed H w hw,neg_sq,show (directions H).l w = 0 from rfl,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  exact hu w hw z hz

theorem existence.{u} (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : Interval.Multiplicative.Initial μ m) :
    ∃ B : Bounds (potential H hm) (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*m/(m+4)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S := by
  obtain ⟨B,hB⟩ := bounds H hm
  have hc := B.scaleIntegrable_of_bounded (A.prices μ) (C := scale H) (fun _ => le_rfl)
  have hμ : (potential H hm).Initial μ := (reference H).initial (by linarith : 2 < m) hi
  refine ⟨B,fun r => ?_,strong_existence A B hμ hc
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (local_bounds H).unique⟩
  rw [Bounds.allows_finite hB,show 2*(m/4)/(1+m/4) = 2*m/(m+4) by
    have : 0 < m := by linarith
    field_simp
    ring]

end SABR

end
end LSV.Calibration.V5
