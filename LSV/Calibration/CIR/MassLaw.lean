/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassDerivative

/-!
# Euler identity and coefficient expansion on a positive box of mass ratios
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncated
open scoped ContDiff
variable {ι : Type} [Fintype ι] {p q : ι → ℝ} {a b : ι → ℝ}

namespace Expr
variable (u : Expr ι) (j : ι) (v : ι → ℝ)

open Chain.Many (lift quot Law)
variable [DecidableEq ι] (o : ι)


def basis (i : ι) (k : ι) : ℝ := if i = k then 1 else 0

theorem scaled_sum :
    (u.scaled j v).eval p = ∑ i, (u.scaled j (basis i)).eval p * v i := by
  induction u with
  | const _ => simp [scaled,eval]
  | ratio i k _ =>
    simp only [scaled,unitRatio,eval,sub_mul,Finset.sum_sub_distrib]
    simp [basis,mul_comm]
  | minus u w h g =>
    simp only [scaled,eval,sub_mul,Finset.sum_sub_distrib,h,g]
  | plus u w h g =>
    simp only [scaled,eval,add_mul,Finset.sum_add_distrib,h,g]
  | times u w h g =>
    simp only [scaled,eval,add_mul,Finset.sum_add_distrib,h,g,Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  | apply f hf u h =>
    simp only [scaled,eval,h,Finset.mul_sum,mul_assoc]

theorem variation_sum :
    (u.variation j v).eval p = ∑ i, (u.variation j (basis i)).eval p * v i := by
  simp only [variation,eval,add_mul,Finset.sum_add_distrib,u.scaled_sum j v]
  simp [basis,mul_comm]

def coefficient (i : ι) := (u.variation j (basis i)).eval

omit [Fintype ι] [DecidableEq ι] in
theorem positive (ha : ∀ i, 0 < a i) (hp : 0 < p o) (hq : quot p o ∈ Icc a b) :
    ∀ i, 0 < p i := by
  intro i
  exact (div_pos_iff_of_pos_right hp).mp ((ha i).trans_le (hq.1 i))

theorem law (ha : ∀ i, 0 < a i) :
    ∃ L, Law a b L o (u.mass j) (u.coefficient j) := by
  have hc : ContDiffOn ℝ 1 (u.mass j) (Icc a b) :=
    (contDiff_apply ℝ ℝ j).contDiffOn.mul (u.smooth ha)
  obtain ⟨L,hL⟩ := Chain.Many.bounds hc
  refine ⟨L,hL,?_,?_⟩
  · intro p hp hq
    have hh := positive o ha hp hq
    rw [u.lift_mass j o hh]
    simp only [coefficient,unchanged _ o hh,← variation_sum]
    simp only [variation,eval,u.euler j hh,add_zero,mass]
  intro f t v hp hq hf
  have hh := positive o ha hp hq
  have ht : ∀ᶠ s in 𝓝 t, ∀ i, 0 < f s i :=
    eventually_all.mpr fun i => (hf i).continuousAt.eventually (lt_mem_nhds (hh i))
  simp only [coefficient,unchanged _ o hh,← variation_sum]
  exact (u.derivative j v hh hf).congr_of_eventuallyEq
    (ht.mono fun _ he => u.lift_mass j o he)

end Expr

end Truncated
end
end LSV.Calibration.CIR
