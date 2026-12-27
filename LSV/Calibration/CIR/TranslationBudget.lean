/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationWindow

/-!
# Removing the reference weight on positive-time price strips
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

variable {R : ℝ}

variable {η : ℝ}


variable {b : ℝ} {f : Field}

theorem strip_budget (hb : 0 < b) (hq : ∀ z ∈ S.box, b ≤ U.F.q.q z)
    (hf : Measurable f) (hn : ∀ z : ℝ × ℝ, z.1 ∈ Ioc 0 D.T → 0 ≤ f z)
    (hu : Budget U.law f K) : Budget S.area f ((S.δ^m*b)⁻¹*K) := by
  let g (z : ℝ × ℝ) := z.1^m*(U.F.q.q z*f z)
  have hi : Integrable g (D.model P).base := by
    rw [Sequence.base_plane]
    exact (U.paid_plane f).1.mp hu.integrable
  have hh : (∫ z, g z ∂S.area) ≤ K := by
    rw [← S.restrict_base P]
    refine (setIntegral_le_integral hi ?_).trans ?_
    · filter_upwards [Sequence.Limit.dates D P] with z hz
      exact mul_nonneg (pow_nonneg hz.1.le _) (mul_nonneg (U.F.q.positive _ hz z.2).le (hn z hz))
    rw [Sequence.base_plane]
    exact (U.paid_plane f).2.symm.le.trans hu.upper
  have h := (show Budget S.area g K from ⟨hi.mono_measure (S.le_base P),hh⟩).scale
    (c := (S.δ^m*b)⁻¹) (by have := S.start; positivity)
  have hd := h.dominate hf.aestronglyMeasurable (by
    filter_upwards [S.ae] with z hz
    have hc := hn z (S.date hz)
    rw [abs_of_nonneg hc,le_inv_mul_iff₀ (by have := S.start; positivity)]
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ S.start.le hz.1.1 _)
      (hq _ hz) hb.le (pow_nonneg (S.date hz).1.le _)) hc)
  exact ⟨hd.1,(le_abs_self _).trans hd.2⟩

def variationCap (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ) (T C K : ℝ) :=
  ((|P.ν-1|+2)*mass T m + secondCost P μ T m)+(C+C)+K

def variationCapFor (reg : Regime) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (m : ℕ) (T C K : ℝ) :=
  ((|P.ν-1|+2)*mass T m + momentCost reg P μ T m)+(C+C)+K

theorem cost_budget (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
    (hb : Budget U.law (U.toll 2) K) :
    Budget U.law U.variationCost (variationCapFor reg P μ m D.T U.N K) :=
  (((U.one_budget.scale (by positivity : 0 ≤ |P.ν-1|+2)).add
    (U.conditional_cost hi)).add (U.energy_budget.1.add U.energy_budget.2)).add hb

theorem translation_budget {C : ℝ} (hm : P.ν ≤ m) (hr : 0 < r)
    (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
    (ht : Budget U.law (U.toll 2) K) (hC : U.N ≤ C)
    (hb : 0 < b) (hq : ∀ z ∈ S.box, b ≤ U.F.q.q z) :
    Integrable U.variationCost S.area ∧ Budget S.area (U.translationWeight r (r^P.ν))
      ((S.δ^m*b)⁻¹*(D.T*ballConstant P D.T m+variationCapFor reg P μ m D.T C K)*r^P.ν) := by
  have h := U.strip_budget hb hq (U.translationWeight_meas r (r^P.ν))
    (fun _ hz => U.translationWeight_pos r (by positivity) hz)
    (U.translationWeight_budget hm hr hi ht)
  refine ⟨(U.strip_budget hb hq U.cost_meas (fun _ _ => (U.cost_pos _).le)
    (U.cost_budget hi ht)).integrable,h.integrable,h.upper.trans ?_⟩
  have := S.start
  rw [mul_assoc ((S.δ^m*b)⁻¹) _ (r^P.ν),add_mul (D.T*ballConstant P D.T m),mul_comm (variationCapFor ..)]
  unfold variationCapFor
  gcongr
end Quadratic.Construction
end
end LSV.Calibration.CIR
