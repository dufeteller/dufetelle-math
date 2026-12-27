/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiEntropy

/-!
# Exact weak and strong Jacobi calibration with two independent boundary indices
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
namespace Jacobi

namespace Orders
variable {H : Inputs} (O : Orders H) {t x y z p q : ℝ}


theorem bounds : ∃ B : Bounds O.potential (directions H), B.betaMax = ↑O.endpoint := by
  obtain ⟨h,hh,hh'⟩ := exists_between O.endpoint_one
  obtain ⟨G,hG,hg⟩ := O.growth hh
  obtain ⟨E,hE,he⟩ := O.entropy
  refine ⟨⟨h,↑O.endpoint,hh,WithTop.coe_lt_coe.mpr hh',G+E,by positivity,?_,?_,
    fun _ hb hb' => O.powers hb (WithTop.coe_lt_coe.mp hb')⟩,rfl⟩
  · intro w hw z hz
    refine (hg w.1 w.2.1 w.2.2 hw.2).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hE.le)
      (le_add_of_nonneg_right (zero_le_one.trans (O.one_budget hz)))
        (zero_le_one.trans (O.one_budget hw.2)) (by positivity)
  have hd : MeasurableSet (data H).domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) (data H).isOpen.measurableSet)
  filter_upwards [ae_restrict_mem hd] with w hw z hz
  rw [show (directions H).l w = 0 from rfl,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  have hu := add_le_add (hg w.1 w.2.1 w.2.2 hw.2) (he w.1 w.2.1 w.2.2 hw.2)
  rw [← add_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (zero_le_one.trans (O.one_budget hz))) (by positivity))

theorem existence.{u} (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : O.Initial μ) :
    ∃ B : Bounds O.potential (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*O.endpoint/(1+O.endpoint)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S := by
  obtain ⟨B,hB⟩ := O.bounds
  have hc := B.scaleIntegrable_of_bounded (A.prices μ) (C := scale H) (fun _ => le_rfl)
  exact ⟨B,fun _ => Bounds.allows_finite hB,strong_existence A B (O.initial hi) hc
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (local_bounds H).unique⟩

end Orders

variable (H : Inputs)

/-- The price may have any integrable positive starting value. -/
theorem deterministic.{u} (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hl : 1 < index H (L H H.θ)) (hr : 1 < index H (R H H.θ)) {y : ℝ} (hy : y ∈ I H)
    (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = y)
    (hx : Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ))) :
    ∃ (O : Orders H) (B : Bounds O.potential (directions H))
      (S : Solution A B μ (A.prices μ)), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S := by
  obtain ⟨O⟩ := admissible H hl hr
  have hi : Integrable (fun w => O.U w.2) (μ : Measure (ℝ × ℝ)) :=
    (integrable_const (O.U y)).congr (hs.mono fun _ hw => by dsimp; rw [hw])
  obtain ⟨B,_,S,hS⟩ := O.existence.{u} A μ
    ⟨hs.mono (fun _ hw => hw.symm ▸ hy),hx,hi⟩
  exact ⟨O,B,S,hS⟩

end Jacobi

end
end LSV.Calibration.V5
