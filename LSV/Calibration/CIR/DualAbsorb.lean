/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualLimit

/-!
# Absorbing the two slope errors in the low exponent estimate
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

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}

variable {V : Flow} {q : ℝ}

theorem amplitude (hB : 0 < B) (hq : 2 < q) :
    ∃ c ∈ Ioc (0:ℝ) 1, B*(2:ℝ)^q*c^q ≤ c/4 := by
  let d := B*(2:ℝ)^q
  have hd : 0 < d := by unfold d; positivity
  let c := min 1 (1/(4*d))
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ 1 := min_le_left _ _
  refine ⟨c,⟨hc,hu⟩,?_⟩
  have he := Real.rpow_le_rpow_of_exponent_ge hc hu hq.le
  rw [rpow_two] at he
  have hj : c*(4*d) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left he hd.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right hj hc.le])

theorem small_slope (hm : 0 < m) (M : ℝ) (hp : 1 < p) (hu : p < 2) :
    ∃ δ > 0, ∃ C > (0:ℝ), ∀ {L U A}, Regular m M L U A → L ≤ δ →
      moment domain (slope U) p ≤ C*moment (box 1) (data U A) p := by
  have h := HolderConjugate.conjExponent hp
  have hq : 2 < p.conjExponent := by
    rw [conjExponent,lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨B,hB,hb⟩ := transfer hm M h hq
  obtain ⟨c,⟨hc,hc'⟩,he⟩ := amplitude hB hq
  have hr := loss_pos M
  refine ⟨c/4,by positivity,6*loss M/c,by positivity,?_⟩
  intro L U A H hl
  have hi := norm_limit h (slope_bdd U) (slope_cont U) (base_bdd H.measurable)
    hc hB (D := 3*loss M*moment domain (data U A) p + L*moment domain (slope U) p)
    (fun hv => hb H (by linarith) hv)
  have hz : 0 ≤ moment domain (slope U) p := integral_nonneg (fun _ => by positivity)
  have hs : domain ⊆ box 1 := prod_mono (Icc_subset_Icc_left (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))
  have hd : moment domain (data U A) p ≤ moment (box 1) (data U A) p :=
    setIntegral_mono_set ((power_bdd (data_bdd U H.measurable) h.pos.le).on_box 1)
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => @hs _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hi,mul_le_mul_of_nonneg_right hl hz,mul_le_mul_of_nonneg_right he hz,
    mul_le_mul_of_nonneg_left hd hr.le]

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
