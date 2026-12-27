/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingJump

/-!
# The family cannot be the marginals of a weak joint evolution, even up to null sets
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


def ContinuousMoments (ν : ℝ) : Prop :=
  ∀ f : smoothCompactTests, ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 1) ∧
    E =ᵐ[volume.restrict (Icc 0 1)] fun t => observable ν t f

include hν

theorem no_evolution : ¬ ContinuousMoments ν := by
  intro h
  obtain ⟨E,hE,he⟩ := h test
  let L := Icc (0:ℝ) (15/16)
  let R := Icc (15/16:ℝ) (31/32)
  have hl : L ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hr : R ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have h₀ : E =ᵐ[volume.restrict L] reference ν := by
    filter_upwards [ae_mono (Measure.restrict_mono hl (le_refl volume)) he,
      ae_restrict_mem (show MeasurableSet L from measurableSet_Icc)] with t ht' ht
    exact ht'.trans (before ht.2 ν)
  have h₁ : E (15/16) = reference ν (15/16) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ) ≠ 15/16) h₀ (hE.mono hl)
      ((reference_cont ν).mono hl) (right_mem_Icc.mpr (by norm_num))
  let G := fun t => 255/256*reference ν t
  have hg : ContinuousOn G R := continuousOn_const.mul ((reference_cont ν).mono hr)
  have ha : ∀ᵐ t ∂volume.restrict R, t ∈ Ioo (15/16:ℝ) (31/32) := by
    rw [show R = Icc (15/16:ℝ) (31/32) from rfl,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have h₂ : (fun t => min (E t) (G t)) =ᵐ[volume.restrict R] E := by
    filter_upwards [ae_mono (Measure.restrict_mono hr (le_refl volume)) he,ha] with t ht' ht
    exact min_eq_left (ht'.trans_le (after hν ht))
  have h₃ : min (E (15/16)) (G (15/16)) = E (15/16) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (15/16:ℝ) ≠ 31/32) h₂ (by have := hE.mono hr; fun_prop)
      (hE.mono hr) (left_mem_Icc.mpr (by norm_num))
  have hp : 0 < reference ν (15/16) := mul_pos
    (price_test (show (15/16:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)).2 (normal_pos hν.1)
  have hu := min_eq_left_iff.mp h₃
  unfold G at hu
  linarith

end Coupling

end
end LSV.Calibration.CIR
