/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FactorialResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! Linear integral equations on a compact time interval. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ}

private noncomputable def integrand (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (f : C(Icc (0 : ℝ) T, E)) (s : ℝ) : E :=
  A (projIcc 0 T hT s) (f (projIcc 0 T hT s))

omit [CompleteSpace E] in
private theorem integrand_continuous (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (f : C(Icc (0 : ℝ) T, E)) :
    Continuous (integrand hT A f) :=
  (A.continuous.comp continuous_projIcc).clm_apply (f.continuous.comp continuous_projIcc)

private noncomputable def integralMap (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, E) →ₗ[ℝ] C(Icc (0 : ℝ) T, E) where
  toFun f :=
    ⟨fun t => ∫ s in 0..t.1, integrand hT A f s,
      by
        have h : Continuous (fun t : ℝ => ∫ s in 0..t, integrand hT A f s) :=
          intervalIntegral.continuous_primitive (fun a b => (integrand_continuous hT A f).intervalIntegrable a b) 0
        exact h.comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    change (∫ s in 0..t.1, integrand hT A (f + g) s) =
      (∫ s in 0..t.1, integrand hT A f s) + (∫ s in 0..t.1, integrand hT A g s)
    simpa only [integrand, ContinuousMap.add_apply, map_add] using
      intervalIntegral.integral_add ((integrand_continuous hT A f).intervalIntegrable (μ := volume) 0 t.1)
        ((integrand_continuous hT A g).intervalIntegrable 0 t.1)
  map_smul' c f := by
    ext t
    change (∫ s in 0..t.1, integrand hT A (c • f) s) = c • ∫ s in 0..t.1, integrand hT A f s
    simpa only [integrand, ContinuousMap.smul_apply, map_smul] using
      intervalIntegral.integral_smul (μ := volume) (a := 0) (b := t.1) c (integrand hT A f)

omit [CompleteSpace E] in
private theorem norm_integralMap_le (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (f : C(Icc (0 : ℝ) T, E)) :
    ‖integralMap hT A f‖ ≤ (‖A‖ * T) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have hb : ∀ s ∈ uIoc (0 : ℝ) t.1, ‖integrand hT A f s‖ ≤ ‖A‖ * ‖f‖ := by
    intro s _
    exact ((A (projIcc 0 T hT s)).le_opNorm _).trans
      (mul_le_mul (A.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg A))
  change ‖∫ s in 0..t.1, integrand hT A f s‖ ≤ _
  calc
    _ ≤ ‖A‖ * ‖f‖ * |t.1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ ≤ ‖A‖ * ‖f‖ * T := by
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_mul_of_nonneg_left t.2.2 (by positivity)
    _ = _ := by ring

private noncomputable def volterra (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (integralMap hT A).mkContinuous (‖A‖ * T) (norm_integralMap_le hT A)

omit [CompleteSpace E] in
private theorem norm_volterra_pow_apply (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (f : C(Icc (0 : ℝ) T, E)) (n : ℕ)
    (t : Icc (0 : ℝ) T) :
    ‖((volterra hT A ^ n) f) t‖ ≤ ‖A‖ ^ n * t.1 ^ n / (n.factorial : ℝ) * ‖f‖ := by
  induction n generalizing t with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, one_mul] using f.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    let g := (volterra hT A ^ n) f
    let C := ‖A‖ * (‖A‖ ^ n / (n.factorial : ℝ) * ‖f‖)
    have hg (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t.1) :
        ‖integrand hT A g s‖ ≤ C * s ^ n := by
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have h := ih ⟨s, hs'⟩
      rw [integrand, projIcc_of_mem hT hs']
      calc
        _ ≤ ‖A ⟨s, hs'⟩‖ * ‖g ⟨s, hs'⟩‖ := (A ⟨s, hs'⟩).le_opNorm _
        _ ≤ ‖A‖ * (‖A‖ ^ n * s ^ n / (n.factorial : ℝ) * ‖f‖) :=
          mul_le_mul (A.norm_coe_le_norm _) h (norm_nonneg _) (norm_nonneg A)
        _ = _ := by dsimp [C]; ring
    have hdom : Continuous (fun s : ℝ => C * s ^ n) := continuous_const.mul (continuous_id.pow n)
    change ‖∫ s in 0..t.1, integrand hT A g s‖ ≤ _
    calc
      _ ≤ ∫ s in 0..t.1, C * s ^ n :=
        intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall hg) (hdom.intervalIntegrable _ _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ ‖A‖]
        dsimp only [C]
        field_simp [show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero,
          show (n : ℝ) + 1 ≠ 0 by positivity]

/-- For a continuous linear system and an integrable forcing, the
integral problem has a unique continuous solution on the entire time
interval. The factorial bound avoids any smallness assumption on
the matrix or the interval. -/
theorem exists_unique_linear_integral_curve (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (source : ℝ → E)
    (hsource : IntervalIntegrable source volume 0 T) (initial : E) :
    ∃! f : C(Icc (0 : ℝ) T, E), ∀ t : Icc (0 : ℝ) T,
      f t = initial + ∫ s in 0..t.1, A (projIcc 0 T hT s) (f (projIcc 0 T hT s)) + source s := by
  let K := volterra hT A
  have hPow (n : ℕ) : ‖(-K)^n‖ ≤ (‖A‖ * T)^n / (n.factorial : ℝ) := by
    refine (norm_neg_pow K n).le.trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
    refine (ContinuousMap.norm_le _ (by positivity)).2 (fun t => ?_)
    refine (norm_volterra_pow_apply hT A f n t).trans ?_
    rw [mul_pow]
    gcongr
    · exact t.2.1
    · exact t.2.2
  obtain ⟨S, hRight, hLeft, _⟩ := exists_resolvent_of_factorial_bound (-K) (‖A‖ * T) hPow
  let data : C(Icc (0 : ℝ) T, E) :=
    ⟨fun t => initial + ∫ s in 0..t.1, source s, by
      have hc : ContinuousOn (fun t : ℝ => ∫ s in 0..t, source s) (Icc 0 T) := by
        rw [← uIcc_of_le hT]
        exact intervalIntegral.continuousOn_primitive_interval' hsource left_mem_uIcc
      exact continuous_const.add hc.domRestrict⟩
  have eq_form (f : C(Icc (0 : ℝ) T, E)) :
      (∀ t : Icc (0 : ℝ) T, f t = initial + ∫ s in 0..t.1, integrand hT A f s + source s) ↔
        (1 + (-K)) f = data := by
    have hInt (t : Icc (0 : ℝ) T) := (integrand_continuous hT A f).intervalIntegrable (μ := volume) 0 t.1
    have hs (t : Icc (0 : ℝ) T) : IntervalIntegrable source volume 0 t.1 :=
      hsource.mono_set (by rw [uIcc_of_le hT, uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)
    constructor
    · intro heq
      ext t
      change f t + -(∫ s in 0..t.1, integrand hT A f s) = initial + ∫ s in 0..t.1, source s
      rw [heq t, intervalIntegral.integral_add (hInt t) (hs t)]
      abel
    · intro heq t
      have h := congrArg (fun p : C(Icc (0 : ℝ) T, E) => p t) heq
      change f t + -(∫ s in 0..t.1, integrand hT A f s) = _ at h
      rw [intervalIntegral.integral_add (hInt t) (hs t)]
      have h' := congrArg (fun x : E => x + ∫ s in 0..t.1, integrand hT A f s) h
      change _ = (initial + ∫ s in 0..t.1, source s) + ∫ s in 0..t.1, integrand hT A f s at h'
      convert h' using 1 <;> abel
  refine ⟨S data, (eq_form _).2 ?_, fun f hf => ?_⟩
  · exact DFunLike.congr_fun hRight data
  · have he := (eq_form f).1 hf
    have hop := DFunLike.congr_fun hLeft f
    change S ((1 + -K) f) = f at hop
    rwa [he, eq_comm] at hop

/-- The integral solution has the prescribed initial trace and solves
the differential system almost everywhere on the open time interval. -/
theorem exists_unique_linear_ae_differential_curve (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (source : ℝ → E)
    (hsource : IntervalIntegrable source volume 0 T) (initial : E) :
    ∃! f : C(Icc (0 : ℝ) T, E),
      (∀ t : Icc (0 : ℝ) T,
        f t = initial + ∫ s in 0..t.1, A (projIcc 0 T hT s) (f (projIcc 0 T hT s)) + source s) ∧
      f ⟨0, le_rfl, hT⟩ = initial ∧
      ∀ᵐ t, t ∈ Ioo (0 : ℝ) T →
        HasDerivAt (fun s => f (projIcc 0 T hT s))
          (A (projIcc 0 T hT t) (f (projIcc 0 T hT t)) + source t) t := by
  obtain ⟨f, hf, hunique⟩ := exists_unique_linear_integral_curve hT A source hsource initial
  refine ⟨f, ⟨hf, ?_, ?_⟩, fun g hg => hunique g hg.1⟩
  · simpa using hf ⟨0, le_rfl, hT⟩
  · let rhs (s : ℝ) := integrand hT A f s + source s
    have hInt : IntervalIntegrable rhs volume 0 T :=
      ((integrand_continuous hT A f).intervalIntegrable 0 T).add hsource
    filter_upwards [hInt.ae_hasDerivAt_integral] with t ht ht'
    have hmem : t ∈ uIcc 0 T := uIcc_of_le hT ▸ Ioo_subset_Icc_self ht'
    have HD := (ht hmem 0 left_mem_uIcc).const_add initial
    apply HD.congr_of_eventuallyEq
    have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) T := Ioo_mem_nhds ht'.1 ht'.2
    refine hnear.mono (fun s hs => ?_)
    have hs' := Ioo_subset_Icc_self hs
    change f (projIcc 0 T hT s) = _
    rw [projIcc_of_mem hT hs']
    exact hf ⟨s, hs'⟩

end DufetelleMath.Analysis
