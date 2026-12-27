/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationDrop

/-!
# From one-sided loss to total variation of the conditional laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}


theorem probability_loss {f g b : ℝ → ℝ} (hf : Integrable f ray) (hg : Integrable g ray)
    (he : (∫ y, f y ∂ray) = ∫ y, g y ∂ray) (hb : Integrable b ray) (hn : ∀ y, 0 ≤ b y)
    (hh : ∀ᵐ y ∂ray, f y-g y ≤ b y) :
    (∫ y, |f y-g y| ∂ray) ≤ 2*∫ y, b y ∂ray := by
  refine (integral_mono_ae (hf.sub hg).abs ((hb.const_mul 2).sub (hf.sub hg)) ?_).trans_eq ?_
  · filter_upwards [hh] with y hy
    simp only [Pi.sub_apply]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [hn y]
  simp only [Pi.sub_apply]
  rw [integral_sub (hb.const_mul _) (show Integrable (fun y => f y-g y) ray from hf.sub hg),integral_const_mul,integral_sub hf hg,he,
    sub_self,sub_zero]

def conditionalGap (z v : ℝ × ℝ) :=
  ∫ y, |U.h.conditional (z,y)-U.h.conditional (v,y)| ∂ray

def rootGap (z v : ℝ × ℝ) (y : ℝ) := (U.biasedRoot z y-U.biasedRoot v y)^2

theorem ordered_gap (hz : U.h.Fibre z) (hv : U.h.Fibre v)
    (hr : 0 < r) (hs : 0 < s) (hle : U.M z ≤ U.M v)
    (hi : Integrable (U.rootGap z v) ray)
    (h : (∫ y, U.rootGap z v y ∂ray) ≤ incrementScale r s*K) (hk : 0 ≤ K) :
    U.conditionalGap z v ≤ 2*(U.translationWeight r s z+U.translationWeight r s v+s*K) := by
  have hm₁ := reg.nonnegative (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)
  have hm₂ := reg.nonnegative (show 0 ≤ U.M v from (Physical.mean_pos _ _).le)
  have hx := U.translationWeight_lower r hs z
  have hy := U.translationWeight_lower r hs v
  have h₁ := (U.smallMass_bounds r hz).1
  have h₂ := (U.smallMass_bounds r hv).1
  have h₃ : 0 ≤ U.X z := U.energy.row_positive _ _
  have h₄ : 0 ≤ U.X v := U.energy.row_positive _ _
  have he := incrementScale_pos hr hs
  have hv' : s ≤ U.translationWeight r s v := by
    refine le_trans ?_ hy
    nlinarith [mul_nonneg hs.le hm₂,
      mul_nonneg hs.le h₄,mul_nonneg hs.le (sq_nonneg (U.F.q.score v))]
  have hz' : U.smallMass r z+s*(1+reg.moment (U.M z)) ≤ U.translationWeight r s z := by
    refine le_trans ?_ hx
    nlinarith [mul_nonneg hs.le h₃,mul_nonneg hs.le (sq_nonneg (U.F.q.score z))]
  by_cases hc : U.M z ≤ s⁻¹
  · have hb := (hz.density.indicator (measurableSet_Iio (a := r)))
    have hj := (hz.biased.1.fun_add hv.biased.1).const_mul s
    have hu := hi.const_mul (s/incrementScale r s)
    have hh := probability_loss hz.density hv.density (hz.mass.trans hv.mass.symm)
      (hb.fun_add (hj.fun_add hu)) (fun y => by
        have hn := indicator_nonneg (s := Iio r) (f := fun w => U.h.conditional (z,w))
          (fun w _ => hz.nonnegative w) y
        unfold rootGap biasedRoot
        positivity) (U.conditional_drop hz hv hr hs hle hc)
    rw [integral_add hb (hj.fun_add hu),integral_add hj hu,integral_const_mul,
      integral_add hz.biased.1 hv.biased.1,hz.biased.2,hv.biased.2,integral_const_mul] at hh
    have hg := mul_le_mul_of_nonneg_left h (div_nonneg hs.le he.le)
    rw [← mul_assoc,div_mul_cancel₀ _ he.ne'] at hg
    refine hh.trans ?_
    unfold smallMass at hz'
    nlinarith [mul_nonneg hs.le hm₁]
  have ht := probability_loss hz.density hv.density (hz.mass.trans hv.mass.symm)
    hz.density hz.nonnegative (ae_of_all _ fun y => sub_le_self _ (hv.nonnegative y))
  rw [hz.mass] at ht
  have hm := (inv_lt_iff_one_lt_mul₀ hs).mp (lt_of_not_ge hc)
  refine ht.trans ?_
  nlinarith [mul_nonneg hs.le hk,mul_le_mul_of_nonneg_left (reg.dominates (U.M z)) hs.le]
end Quadratic.Construction
end
end LSV.Calibration.CIR
