/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingCost

/-!
# Exact calibration for Heston, 3/2 and mixed 4/2 in the CIR coordinate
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
namespace CIRLoading

namespace Orders
variable {H : Inputs} (O : Orders H) {p m y z : ℝ}


theorem bounds : ∃ B : Bounds O.potential (directions H), B.betaMax = ↑O.endpoint := by
  obtain ⟨h,hh,hh'⟩ := exists_between O.endpoint_one
  let C := (G H)^h*2^h*2
  have hc : 0 < C := by have := G_pos H;unfold C;positivity
  have hf := O.fee_pos
  refine ⟨⟨h,↑O.endpoint,hh,WithTop.coe_lt_coe.mpr hh',C+O.fee,by positivity,?_,?_,
    fun _ hb hb' => O.powers hb (WithTop.coe_lt_coe.mp hb')⟩,rfl⟩
  · intro w hw z hz
    refine (O.characteristic hh hh' w.1 w.2.1 hw.2).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hf.le)
      (le_add_of_nonneg_right (zero_le_one.trans (O.one_R hz)))
        (zero_le_one.trans (O.one_R hw.2)) (by positivity)
  have hd : MeasurableSet (data H).domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) (data H).isOpen.measurableSet)
  filter_upwards [ae_restrict_mem hd] with w hw z hz
  rw [show (directions H).l w = 0 from rfl,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  have hu := add_le_add (O.characteristic hh hh' w.1 w.2.1 hw.2) (O.entropy w.1 w.2.1 hw.2)
  rw [← add_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (zero_le_one.trans (O.one_R hz))) (by positivity))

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
    (hf : 1 < index H) {y : ℝ} (hy : 0 < y)
    (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = y)
    (hx : Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ))) :
    ∃ (O : Orders H) (B : Bounds O.potential (directions H))
      (S : Solution A B μ (A.prices μ)), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S := by
  obtain ⟨O⟩ := admissible H hf
  have hi (p : ℝ) : Integrable (fun w => w.2^p) (μ : Measure (ℝ × ℝ)) :=
    (integrable_const (y^p)).congr (hs.mono fun _ hw => by dsimp; rw [hw])
  obtain ⟨B,_,S,hS⟩ := O.existence.{u} A μ
    ⟨hs.mono (fun _ hw => hw.symm ▸ hy),hx,hi _,hi _⟩
  exact ⟨O,B,S,hS⟩

end CIRLoading

end
end LSV.Calibration.V5
