/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainRule

/-!
# Lemma 6 for smooth functions of the logarithm of the ratio
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_pos radius_le)
variable {P Q B S E U F G R J ψ η : Field} {α β φ : ℝ → ℝ}


open scoped ContDiff

structure Bounds (a b L : ℝ) (α : ℝ → ℝ) : Prop where
  pos : 0 < L
  bound : ∀ z ∈ Icc a b, |α z| ≤ L
  lip : ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |α z-α w| ≤ L*|z-w|

theorem bounds (h : ContDiffOn ℝ 1 α (Icc a b)) : ∃ L, Bounds a b L α := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨D,hD⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨max C (D+1:ℝ),lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun z hz => (hC z hz).trans (le_max_left _ _),fun z hz w hw => ?_⟩
  have hh := hD.dist_le_mul z hz w hw
  rw [Real.dist_eq,Real.dist_eq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right one_pos.le).trans (le_max_right _ _)) (abs_nonneg _))

structure Cutoff (c d K L : ℝ) (ψ : Field) : Prop where
  pos : 0 < L
  meas : Measurable ψ
  zero : ∀ t ∈ Icc c d, ∀ x, K < |x| → ψ (t,x) = 0
  bdd : ∀ t ∈ Icc c d, ∀ x, |ψ (t,x)| ≤ L
  lip : ∀ t ∈ Icc c d, ∀ x y, |ψ (t,y)-ψ (t,x)| ≤ L*|x-y|

theorem Cutoff.probe (T : Cutoff c d K L ψ) (hm : Measurable α) (ha : Bounds a b M α) :
    Probe a b c d K (L*M) ψ α := by
  refine ⟨T.meas,hm,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨mul_pos T.pos ha.pos,((row_meas T.meas t).comp measurable_fst).mul
    (hm.comp measurable_snd),fun y z hz => ?_,fun y hy z _ => ?_,fun x y z hz w hw => ?_⟩
  · rw [mask,abs_mul]
    exact mul_le_mul (T.bdd t ht _) (ha.bound z hz) (abs_nonneg _) T.pos.le
  · rw [mask,T.zero t ht y hy,zero_mul]
  unfold mask
  rw [show ψ (t,y)*α z-ψ (t,x)*α w = (ψ (t,y)-ψ (t,x))*α z+ψ (t,x)*(α z-α w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (T.lip t ht x y) (ha.bound z hz) (abs_nonneg _)
      (mul_nonneg T.pos.le (abs_nonneg _)))
    (mul_le_mul (T.bdd t ht _) (ha.lip z hz w hw) (abs_nonneg _) T.pos.le)).trans_eq (by ring)

def first (f : ℝ → ℝ) (z : ℝ) := f (log z) + deriv f (log z)
def second (f : ℝ → ℝ) (z : ℝ) := -z * deriv f (log z)

theorem log_shape (ha : 0 < a) (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    (∃ M, Shape a b M (fun z => z*f (log z)) (first f) (second f)) ∧
    (∃ L, Bounds a b L (first f)) ∧ (∃ L, Bounds a b L (second f)) := by
  have hl : ContDiffOn ℝ 1 log (Icc a b) :=
    contDiffOn_id.log fun z hz => (ha.trans_le hz.1).ne'
  have hg := (hf.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn hl
  have hd : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hi := (hd.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn hl
  obtain ⟨M,hM⟩ := bounds (contDiffOn_id.mul hg)
  refine ⟨⟨M,hM.pos,hM.bound,hM.lip,fun z hz => ?_,fun z _ => ?_⟩,
    bounds (hg.add hi),bounds (contDiffOn_id.neg.mul hi)⟩
  · have hn := (ha.trans_le hz.1).ne'
    convert (hasDerivAt_id' z).fun_mul
      (((hf.differentiable (by simp)) (log z)).hasDerivAt.comp z (Real.hasDerivAt_log hn)) using 1
    <;> first | rfl | (simp only [Function.comp_apply,first]; field_simp)
  unfold second first
  ring

/-- (10.7) with the spatial derivative acting on the product of the test
and each coefficient. No space derivative of Q occurs. -/
theorem lemma_six (H : Equations a b c d P Q B F G R J)
    (ha : 0 < a) (hcd : c ≤ d) (hK : 0 < K) (W : Budget c d K B S E F)
    (W' : Budget c d K B S E G) (hf : ContDiff ℝ ∞ f)
    (ht : ∀ᵐ y : ℝ, TimeTest c d (fun t => ψ (t,y)) (fun t => η (t,y)))
    (T : Cutoff c d K L ψ) (T' : Cutoff c d K L η) :
    action c d K ψ η (first f) B P F R + action c d K ψ η (second f) B Q G J = 0 := by
  obtain ⟨⟨_,hs⟩,⟨_,h1⟩,⟨_,h2⟩⟩ := log_shape ha hf b
  have hd : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hm : Measurable (first f) :=
    (hf.continuous.measurable.comp measurable_log).add (hd.continuous.measurable.comp measurable_log)
  have hn : Measurable (second f) :=
    measurable_id.neg.mul (hd.continuous.measurable.comp measurable_log)
  exact H.chain hcd hK W W' hs ht (T.probe hm h1) (T'.probe hm h1)
    (T.probe hn h2) (T'.probe hn h2)

end Chain

end
end LSV.Calibration.CIR
