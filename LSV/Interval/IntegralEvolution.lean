/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Evolution of a finite vector by a measurable field

The exponential weight makes the integral equation contractive on an
arbitrary compact time interval. The field only needs to be integrable
along continuous paths and uniformly Lipschitz in the vector. There is
no differentiability or continuity assumption in time.
-/

open MeasureTheory Set Real
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

private theorem exp_integral_bound {L : ℝ} (hl : 0 < L)
    {t : ℝ} (ha : a ≤ t) (M : ℝ) (hm : 0 ≤ M) :
    (∫ s in Ioc a t, M * exp (L*s)) ≤ M * (L⁻¹ * exp (L*t)) := by
  rw [← intervalIntegral.integral_of_le ha,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp hl.ne',integral_exp,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ (exp_pos _).le) (inv_pos.mpr hl).le) hm

omit [CompleteSpace E] in
private theorem weighted_estimate {f g : ℝ → E} {t : ℝ} (ha : a ≤ t)
    (hf : IntegrableOn f (Ioc a t)) (hg : IntegrableOn g (Ioc a t))
    {L M : ℝ} (hl : 0 < L) (hm : 0 ≤ M)
    (hd : ∀ s ∈ Ioc a t, ‖f s - g s‖ ≤ M * exp (L*s)) (x₀ : E) :
    dist (exp (-(L*t)) • (x₀ + ∫ s in Ioc a t, f s))
      (exp (-(L*t)) • (x₀ + ∫ s in Ioc a t, g s)) ≤ L⁻¹ * M := by
  have hc : Continuous (fun s => M * exp (L * s)) := by fun_prop
  have hi : IntegrableOn (fun s => M * exp (L*s)) (Ioc a t) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle : (∫ s in Ioc a t, ‖f s - g s‖) ≤ M * (L⁻¹ * exp (L*t)) :=
    (integral_mono_ae (hf.sub hg).norm hi
      ((ae_restrict_mem measurableSet_Ioc).mono hd)).trans (exp_integral_bound hl ha M hm)
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← integral_sub hf hg,
    norm_smul,Real.norm_of_nonneg (exp_pos _).le,exp_neg]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hle)
    (inv_pos.mpr (exp_pos _)).le).trans_eq ?_
  field_simp

/-- Solve the integral equation for the requested initial vector. The
extension of the output to ℝ is only for evaluating ordinary integrals. -/
theorem integral_evolution (hab : a ≤ b) (F : ℝ → E → E) (x₀ : E)
    (hi : ∀ u : ℝ → E, Continuous u → IntegrableOn (fun s => F s (u s)) (Icc a b))
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ s ∈ Icc a b, ∀ x y, ‖F s x - F s y‖ ≤ K * ‖x - y‖) :
    ∃ u : ℝ → E, Continuous u ∧ u a = x₀ ∧ IntegrableOn (fun s => F s (u s)) (Icc a b) ∧
      ∀ t ∈ Icc a b, u t = x₀ + ∫ s in Ioc a t, F s (u s) := by
  let c := K + 1
  have hc : 0 < c := by unfold c; linarith
  let lift (u : C(Icc a b,E)) (s : ℝ) := exp (c*s) • u (projIcc a b hab s)
  have hl (u : C(Icc a b,E)) : Continuous (lift u) := by
    have h : Continuous (fun s : ℝ => exp (c*s)) := by fun_prop
    exact h.smul (u.continuous.comp continuous_projIcc)
  let G (u : C(Icc a b,E)) (s : ℝ) := F s (lift u s)
  have hG (u : C(Icc a b,E)) : IntegrableOn (G u) (Icc a b) := hi _ (hl u)
  let T (u : C(Icc a b,E)) : C(Icc a b,E) := {
    toFun := fun t => exp (-(c*t.val)) • (x₀ + ∫ s in Ioc a t.val, G u s)
    continuous_toFun := by
      have hh := (intervalIntegral.continuousOn_primitive (hG u)).domRestrict
      have he : Continuous (fun t : Icc a b => exp (-(c*t.val))) := by fun_prop
      exact he.smul (continuous_const.add hh)
  }
  let k : ℝ≥0 := ⟨c⁻¹*K,mul_nonneg (inv_pos.mpr hc).le hK⟩
  have hk : k < 1 := by
    change c⁻¹*K < (1 : ℝ)
    rw [inv_mul_lt_iff₀ hc]
    unfold c
    linarith
  have ht : ContractingWith k T := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
    have hsub : Ioc a t.val ⊆ Icc a b :=
      fun _ hs => ⟨hs.1.le,hs.2.trans t.property.2⟩
    have hd (s : ℝ) (hs : s ∈ Ioc a t.val) :
        ‖G u s - G v s‖ ≤ K * dist u v * exp (c*s) := by
      apply (hL _ (hsub hs) (lift u s) (lift v s)).trans
      unfold lift
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le, ← dist_eq_norm,
        mul_assoc K, mul_comm (dist u v)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le) hK
    change dist (T u t) (T v t) ≤ c⁻¹*K*dist u v
    rw [mul_assoc]
    exact weighted_estimate t.property.1 ((hG u).mono_set hsub) ((hG v).mono_set hsub)
      hc (mul_nonneg hK dist_nonneg) hd x₀
  let u := ContractingWith.fixedPoint T ht
  have hu : T u = u := ht.fixedPoint_isFixedPt
  have he (t : ℝ) (ht' : t ∈ Icc a b) :
      lift u t = x₀ + ∫ s in Ioc a t, F s (lift u s) := by
    have hpt : exp (-(c*t)) • (x₀ + ∫ s in Ioc a t, G u s) = u ⟨t,ht'⟩ :=
      congrArg (fun p : C(Icc a b,E) => p ⟨t,ht'⟩) hu
    unfold lift
    rw [projIcc_of_mem hab ht', ← hpt,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]
  refine ⟨lift u,hl u,?_,hG u,he⟩
  simpa using he a (left_mem_Icc.mpr hab)

end
end LSV.Interval
