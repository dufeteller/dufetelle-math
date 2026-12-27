/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualAbsorb

/-!
# Removing the weight on an interior price interval after time reversal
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

def window := rect (0,1/8) (1/16)

theorem inside (h : z ∈ window) : z ∈ domain := by
  obtain ⟨⟨ht,hu⟩,⟨hx,hy⟩⟩ := h
  norm_num at ht hu hx hy
  exact ⟨⟨by linarith,hu⟩,by constructor <;> linarith⟩

theorem away (h : z ∈ window) : 1/16384 ≤ cutWeight (back z.1,z.2) := by
  rw [cut_eq (back_mem (inside h).1) (inside h).2]
  obtain ⟨⟨ht,hu⟩,⟨hx,hy⟩⟩ := h
  norm_num at ht hu hx hy
  have ha : 1/64 ≤ -back z.1 := by unfold back; linarith
  have hb : 1/16 ≤ z.2 := by linarith
  have hc : 1/16 ≤ 1/4-z.2 := by linarith
  exact (show (1:ℝ)/16384 = (1/64)*(1/16*(1/16)) by norm_num).trans_le
    (mul_le_mul ha (mul_le_mul hb hc (by norm_num) (by linarith)) (by norm_num) (by linarith))

theorem unweight (U : Flow) (hp : 0 ≤ p) :
    moment window U.g p ≤ (16384:ℝ)^p*moment domain (slope U) p := by
  have hi := power_bdd (rev_bdd (slope_bdd U)) hp
  have hw : IsCompact window := rect_compact _ _
  have hs : window ⊆ domain := fun _ h => inside h
  have he := setIntegral_mono_set (on_compact hi domain_compact)
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => @hs _)
  rw [← rev_norm (slope_bdd U) hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← integral_const_mul]
  apply integral_mono_ae (on_compact (power_bdd U.bg hp) hw)
    ((on_compact hi hw).const_mul _)
  filter_upwards [ae_restrict_mem hw.measurableSet] with z hz
  change |U.g z|^p ≤ (16384:ℝ)^p*|rev (slope U) z|^p
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 16384) (abs_nonneg _)]
  apply rpow_le_rpow (abs_nonneg _) _ hp
  have hh : back (back z.1) = z.1 := by unfold back; ring
  simp only [rev,slope,hh,Prod.mk.eta,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right ((away hz).trans (le_abs_self _)) (abs_nonneg (U.g z))]

theorem local_power (hm : 0 < m) (M : ℝ) (hp : 1 < p) (hu : p < 2) :
    ∃ δ > 0, ∃ C > (0:ℝ), ∀ {L U A}, Regular m M L U A → L ≤ δ →
      moment window U.g p ≤ C*moment (box 1) (data U A) p := by
  obtain ⟨δ,hδ,C,hC,h⟩ := small_slope hm M hp hu
  refine ⟨δ,hδ,16384^p*C,by positivity,?_⟩
  intro L U A H hl
  rw [mul_assoc]
  exact (unweight U (by linarith : 0 ≤ p)).trans
    (mul_le_mul_of_nonneg_left (h H hl) (by positivity))

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
