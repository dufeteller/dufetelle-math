/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiBounds

/-!
# Exact weak and strong one-factor Bergomi calibration under (H)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Bergomi

variable (H : Inputs) {t x y z l : ℝ}


theorem positive (hl : 2*H.γ < l) : 0 < l := lt_trans (mul_pos two_pos H.hg) hl

theorem bounds (hl : 2*H.γ < l) :
    ∃ B : Bounds (potential H (positive H hl)) (directions H),
      B.betaMax = ↑(endpoint H l) := by
  obtain ⟨h,hh,hh'⟩ := exists_between (lt_min (endpoint_one H hl) (by norm_num : (1:ℝ) < 2))
  have hg := gap_pos H
  have hf : 0 ≤ fee H l := by unfold fee; positivity
  let G := 2*fee H l+2
  let K := (fee H l+(H.ρ*(H.γ/2))^2)/gap H
  have hp : 0 < G := by unfold G; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have hs (y z : ℝ) : G*U l y ≤ (G+K)*(U l y+U l z) :=
    mul_le_mul (le_add_of_nonneg_right hk)
      (le_add_of_nonneg_right (zero_le_one.trans (lower l z)))
      (zero_le_one.trans (lower l y)) (by positivity)
  have he (y : ℝ) : ((-H.κ*y)^2+(H.ρ*(H.γ/2))^2)/gap H ≤ K*U l y := by
    unfold K
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hg.le
    linarith only [drift_square H (positive H hl) y,
      mul_le_mul_of_nonneg_left (lower l y) (sq_nonneg (H.ρ*(H.γ/2)))]
  have hu := growth H (lt_min_iff.mp hh').2.le (positive H hl)
  refine ⟨⟨h,↑(endpoint H l),hh,WithTop.coe_lt_coe.mpr (lt_min_iff.mp hh').1,
    G+K,by positivity,fun w _ z _ => (hu w.2.2).trans (hs _ z),?_,
    fun _ hb hb' => powers H hb (WithTop.coe_lt_coe.mp hb')⟩,rfl⟩
  have hm : MeasurableSet (data H).domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) (data H).isOpen.measurableSet)
  filter_upwards [ae_restrict_mem hm] with w hw z hz
  obtain ⟨t,x,y⟩ := w
  rw [drift,mixed H hw.1,show (directions H).l (t,x,y) = 0 from rfl,zero_pow
    (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  have ha := add_le_add (hu y) (he y)
  rw [← add_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (zero_le_one.trans (lower l z))) (by positivity))

theorem existence.{u} (hl : 2*H.γ < l) (A : Target (data H))
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
    (hx : Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ))) :
    ∃ B : Bounds (potential H (positive H hl)) (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*endpoint H l/(1+endpoint H l)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S := by
  obtain ⟨B,hB⟩ := bounds H hl
  have hc : B.ScaleIntegrable (A.prices μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp_rw [scale_eq H ht]
    exact integrable_const _
  have hi : (potential H (positive H hl)).Initial μ := by
    refine ⟨ae_of_all _ (fun _ => mem_univ _),hx,(integrable_const (U l 0)).congr ?_⟩
    filter_upwards [hs] with w hw
    rw [hw]
    rfl
  exact ⟨B,fun _ => Bounds.allows_finite hB,strong_existence A B hi hc
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (local_bounds H).unique⟩

end Bergomi


end
end LSV.Calibration.V5
