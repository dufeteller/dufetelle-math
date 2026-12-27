/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyChain

/-!
# Chain rule on smooth bounded ratio boxes and compact spacetime tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {o : ι} {p q : ι → ℝ} {φ : (ι → ℝ) → ℝ} {α : ι → (ι → ℝ) → ℝ}

variable {P F R : ι → Field} {B : ℝ × ℝ → ι → ℝ} {S E ψ η χ : Field}

theorem bounds (h : ContDiffOn ℝ 1 φ (Icc a b)) : ∃ L, Bounds a b L φ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨D,hD⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨max C (D+1:ℝ),lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun z hz => (hC z hz).trans (le_max_left _ _),fun z hz w hw => ?_⟩
  have hh := hD.dist_le_mul z hz w hw
  rw [Real.dist_eq,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right one_pos.le).trans (le_max_right _ _)) (norm_nonneg _))

theorem probe (T : Cutoff c d K L ψ) (hm : Measurable φ) (ha : Bounds a b M φ) :
    Probe a b c d K (L*M) ψ φ := by
  refine ⟨T.meas,hm,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨mul_pos T.pos ha.pos,((row_meas T.meas t).comp measurable_fst).mul
    (hm.comp measurable_snd),fun y z hz => ?_,fun y hy z _ => ?_,fun x y z hz w hw => ?_⟩
  · rw [mask,abs_mul]
    exact mul_le_mul (T.bdd t ht _) (ha.bound z hz) (abs_nonneg _) T.pos.le
  · rw [mask,T.zero t ht y hy,zero_mul]
  unfold mask
  rw [show ψ (t,y)*φ z-ψ (t,x)*φ w = (ψ (t,y)-ψ (t,x))*φ z+ψ (t,x)*(φ z-φ w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (T.lip t ht x y) (ha.bound z hz) (abs_nonneg _)
      (mul_nonneg T.pos.le (abs_nonneg _)))
    (mul_le_mul (T.bdd t ht _) (ha.lip z hz w hw) (abs_nonneg _) T.pos.le)).trans_eq (by ring)


theorem Equations.pulse (H : Equations a b o c d P F R B)
    (hcd : c ≤ d) (W : ∀ i, Budget c d K B S E (F i))
    (hs : Law a b M o φ α) (hw : Pulse c d K L ψ η χ)
    (hm : ∀ i, Measurable (α i)) (hd : ∀ i, ContDiffOn ℝ 1 (α i) (Icc a b)) :
    ∑ i, action c d K ψ η (α i) B (P i) (F i) (R i) = 0 := by
  apply H.chain hcd hw.pos W hs hw.dt
  intro i
  obtain ⟨l,hl⟩ := bounds (hd i)
  exact ⟨L*l,probe hw.test (hm i) hl,probe hw.time (hm i) hl⟩

end Chain.Many
end
end LSV.Calibration.CIR
