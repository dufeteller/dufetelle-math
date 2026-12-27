/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorMargin

/-!
# CIR Lemma 2, the interior divergence estimate (3.4) and (16)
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

variable {S : Set Pt} {D F : Field} {δ C : ℝ}

variable {W : Strip S}

variable {Q : Set Pt} {η : ℝ}


def lp (S : Set Pt) (f : Field) (p : ℝ) := (moment S f p)^(1/p)

theorem root_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < p) :
    (x+y)^(1/p) ≤ x^(1/p) + y^(1/p) := by
  have hh : 0 < p := by linarith
  exact_mod_cast NNReal.rpow_add_le_add_rpow (⟨x,hx⟩ : ℝ≥0) (⟨y,hy⟩ : ℝ≥0)
    (by positivity : 0 ≤ 1/p) ((div_le_iff₀ hh).mpr (by linarith))

/-- The constant is chosen before the location, both rectangles, the coefficients
and the solution. Only the size bound and the lower margin enter. -/
theorem estimate_sixteen (hm : 0 < m) (M L : ℝ) (hk : 0 ≤ K) (hp : 1 < p)
    (hr : 0 < R) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∀ {z Q S} {W : Strip S} {A D F}, Margin z R η Q S →
      Local m M L K W A D F →
      lp Q W.g p ≤ B*(lp S W.u p + lp S F p) := by
  obtain ⟨C,hC,h⟩ := power_estimate hm M L hk hp hr hη
  refine ⟨C^(1/p),by positivity,?_⟩
  intro z Q S W A D F H H'
  have hu := moment_pos S W.u p
  have hf := moment_pos S F p
  have he := rpow_le_rpow (moment_pos ..) (h H H')
    (div_nonneg one_pos.le (by linarith : 0 ≤ p))
  rw [mul_rpow hC.le (add_nonneg hu hf)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (root_add hu hf hp) (by positivity))

def panel (z : Pt) (a b : ℝ) := Icc (z.1-a) z.1 ×ˢ Icc (z.2-b) (z.2+b)

theorem rectangles {a b : ℝ} (ha : a ≤ R^2) (hb : b ≤ R) (hs : IsCompact S)
    (he : panel z (a+η^2) (b+η) ⊆ S) : Margin z R η (panel z a b) S := by
  refine ⟨measurableSet_Icc.prod measurableSet_Icc,hs,
    prod_mono (Icc_subset_Icc_left (by linarith)) (Icc_subset_Icc (by linarith) (by linarith)),?_⟩
  rintro w ⟨⟨hl,hu⟩,⟨hx,hy⟩⟩ v ht hm hn
  obtain ⟨_,hi⟩ := abs_le.mp hm
  obtain ⟨hj,hk⟩ := abs_le.mp hn
  exact he ⟨⟨by linarith,ht⟩,by constructor <;> linarith⟩

end InteriorLp

end
end LSV.Calibration.CIR
