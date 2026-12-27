/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorAbsorb

/-!
# Interior Lp estimate with divergence forcing and bounded drift for p ≥ 2
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

theorem power_bound (hm : 0 < m) (M L : ℝ) (hp : 2 ≤ p) :
    ∃ C > 0, ∀ {U : Flow} {A : Field}, Regular m M L U A →
      moment core U.g p ≤ C*moment (box 1) (data U A) p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    refine ⟨base m M,base_pos hm M,fun H => ?_⟩
    simp only [moment,rpow_two,sq_abs]
    exact H.energy_control
  exact high_power hm M L h

def Equation (K : ℝ) (U : Flow) (A D F : Field) : Prop :=
  ∀ z ∈ box 1, |D z| ≤ K ∧ U.v z = A z*U.g z + D z*U.u z + F z

theorem data_control (hK : 0 ≤ K) (hp : 0 ≤ p) (H : Regular m M L U A)
    {D F : Field} (hf : Bdd F) (h : Equation K U A D F) :
    moment (box 1) (data U A) p ≤
      (2+K)^p * (moment (box 1) U.u p + moment (box 1) F p) := by
  have hh (z : Pt) (hz : z ∈ box 1) :
      |data U A z|^p ≤ (2+K)^p * (|U.u z|^p + |F z|^p) := by
    obtain ⟨hd,hv⟩ := h z hz
    have hu : U.error A z = D z*U.u z+F z := by rw [Flow.error,hv]; ring
    let B := max |U.u z| |F z|
    have hb : 0 ≤ B := (abs_nonneg _).trans (le_max_left ..)
    have hx : |data U A z| ≤ (2+K)*B := by
      rw [data,abs_of_nonneg (by positivity),hu]
      have he := abs_add_le (D z*U.u z) (F z)
      rw [abs_mul] at he
      have hl : |U.u z| ≤ B := le_max_left ..
      have hr : |F z| ≤ B := le_max_right ..
      linarith only [he,hl,hr,mul_le_mul hd hl (abs_nonneg _) hK]
    refine (rpow_le_rpow (abs_nonneg _) hx hp).trans ?_
    rw [mul_rpow (by positivity : 0 ≤ 2+K) hb]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases max_choice |U.u z| |F z| with he | he <;> unfold B <;> rw [he]
    · exact le_add_of_nonneg_right (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have hi := (power_bdd U.bu hp).on_box 1
  have hj := (power_bdd hf hp).on_box 1
  have he := integral_mono_ae ((power_bdd (data_bdd U H.measurable) hp).on_box 1)
    ((hi.fun_add hj).const_mul ((2+K)^p)) ((ae_restrict_mem (box_compact 1).measurableSet).mono hh)
  rw [integral_const_mul,integral_add hi hj] at he
  exact he

theorem interior_ge_two (hm : 0 < m) (M L : ℝ) (hK : 0 ≤ K) (hp : 2 ≤ p) :
    ∃ C > 0, ∀ {U : Flow} {A D F : Field}, Regular m M L U A → Bdd F → Equation K U A D F →
      moment core U.g p ≤ C*(moment (box 1) U.u p + moment (box 1) F p) := by
  obtain ⟨C,hC,h⟩ := power_bound hm M L hp
  refine ⟨C*(2+K)^p,by positivity,?_⟩
  intro U A D F H hf he
  rw [mul_assoc]
  exact (h H).trans (mul_le_mul_of_nonneg_left (data_control hK (by linarith) H hf he) hC.le)

end InteriorLp

end
end LSV.Calibration.CIR
