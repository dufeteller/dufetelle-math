/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationLines

/-!
# Spatial modulus of the reference density and the conditional laws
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


theorem price_ac_line (hl : U.OnLine S t) (hx : x ≤ u) :
    (∫ y in Ioc x u, U.F.q.q (t,y)*U.F.q.score (t,y)) = U.F.q.q (t,u)-U.F.q.q (t,x) := by
  obtain ⟨f,he,hc,ha,hd⟩ := hl.derivative.line
  have ht : t ∈ Ioc 0 D.T := ⟨S.start.trans_le hl.time.1,hl.time.2⟩
  have hh := Measure.eq_of_ae_eq he hc (U.F.q.continuous _ ht)
  rw [← congrFun hh u,← congrFun hh x,← (ha x u).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hx]
  exact integral_congr_ae (ae_restrict_of_ae (hd.mono fun _ hy => hy.deriv.symm))

theorem price_increment (hl : U.OnLine S t) (hs : 0 < s) (hB : 0 < B)
    (hb : ∀ y ∈ Icc (-S.K) S.K, U.F.q.q (t,y) ≤ B)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K)
    (hlx : x ≤ u) (hd : u-x ≤ s^2) :
    |U.F.q.q (t,u)-U.F.q.q (t,x)| ≤ B*(s+s*U.lineCost S t) := by
  have hi : Ioc x u ⊆ Icc (-S.K) S.K :=
    fun _ h => ⟨hx.1.trans h.1.le,h.2.trans hu.2⟩
  have hc : IntegrableOn (fun y => U.variationCost (t,y)) (Icc (-S.K) S.K) := hl.cost
  have hj := hc.mono_set hi
  have hv := (integrable_const (s⁻¹)).fun_add (hj.const_mul s)
  rw [← U.price_ac_line hl hlx,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hv.const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (U.F.q.positive t
      ⟨S.start.trans_le hl.time.1,hl.time.2⟩ y)]
    refine mul_le_mul (hb _ (hi hy)) ?_ (abs_nonneg _) hB.le
    have hg : U.F.q.score (t,y)^2 ≤ U.variationCost (t,y) := by
      have hh : 0 ≤ U.X (t,y) := U.energy.row_positive _ _
      nlinarith [(U.cost_lower (t,y)).1,reg.nonnegative (show 0 ≤ U.M (t,y) from (Physical.mean_pos _ _).le)]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hs.le))
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add,mul_inv_cancel₀ hs.ne']
    rw [← sq_abs (U.F.q.score (t,y))]
    nlinarith [sq_nonneg (s*|U.F.q.score (t,y)|-1),sq_abs (U.F.q.score (t,y)),
      sq_nonneg (s*|U.F.q.score (t,y)|)]
  rw [integral_const_mul,integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul,setIntegral_const,Real.volume_real_Ioc_of_le hlx,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ((mul_inv_le_iff₀ hs).mpr (by rwa [← sq]))
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hc
      (ae_of_all _ fun _ => (U.cost_pos _).le) (ae_of_all _ hi)) hs.le)) hB.le
end Quadratic.Construction
end
end LSV.Calibration.CIR
