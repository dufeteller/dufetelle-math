/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-! Absolute continuity and the energy identity for Bochner primitives. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.Analysis

/-- The absolutely continuous primitive of an interval-integrable Bochner field. -/
theorem absolutelyContinuousOnInterval_bochnerPrimitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in c..t, f s) a b := by
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ,hδ,hn⟩ := hnorm ε hε
  refine ⟨δ,hδ,fun (n,I) hI hlen => ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => ?_)) (hn (n,I) hI hlen)
  obtain ⟨hx,hy⟩ := hI.1 i hi
  have iF (t : ℝ) (ht : t ∈ uIcc a b) : IntervalIntegrable f volume c t :=
    hf.mono_set (uIcc_subset_uIcc hc ht)
  rw [dist_eq_norm, Real.dist_eq, integral_interval_sub_left (iF _ hx) (iF _ hy),
    integral_interval_sub_left (iF _ hx).norm (iF _ hy).norm]
  exact norm_integral_le_abs_integral_norm

/-- The norm energy of a Bochner primitive in a real Hilbert space, with
no continuity assumption on its derivative. -/
theorem bochner_primitive_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    ‖∫ s in 0..t, f s‖ ^ 2 = ∫ s in 0..t, 2 * ⟪∫ r in 0..s, f r,f s⟫_ℝ := by
  let G (s : ℝ) := ∫ r in 0..s, f r
  have ac := absolutelyContinuousOnInterval_bochnerPrimitive hf left_mem_uIcc
  have acN : AbsolutelyContinuousOnInterval (fun s => ‖G s‖) 0 t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval ac
  have acS : AbsolutelyContinuousOnInterval (fun s => ‖G s‖ ^ 2) 0 t := by
    simpa only [pow_two] using acN.fun_mul acN
  calc
    ‖G t‖ ^ 2 = ∫ s in 0..t, deriv (fun q => ‖G q‖ ^ 2) s := by
      rw [acS.integral_deriv_eq_sub]
      simp [G]
    _ = _ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht]
      filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) t) hf.ae_hasDerivAt_integral,
        ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hd hs
      have hs' : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hs
      have hd' : HasDerivAt G (f s) s := hd hs' 0 left_mem_uIcc
      exact hd'.norm_sq.deriv

private theorem exp_mul_integral_primitive (a : ℝ) (F : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    Real.exp (a * t) * (∫ s in 0..t, F s) =
      ∫ s in 0..t, Real.exp (a * s) * (F s + a * ∫ q in 0..s, F q) := by
  let e (s : ℝ) := Real.exp (a * s)
  let G (s : ℝ) := ∫ q in 0..s, F q
  have ce : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have acG := hF.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have ac : AbsolutelyContinuousOnInterval (fun s => e s * G s) 0 t :=
    ce.contDiffOn.absolutelyContinuousOnInterval.fun_mul acG
  have hd (s : ℝ) : HasDerivAt e (e s * a) s := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul a).exp
  have d0 : e 0 * G 0 = 0 := by simp [G]
  calc
    e t * G t = ∫ s in 0..t, deriv (fun v => e v * G v) s := by
      rw [ac.integral_deriv_eq_sub]
      rw [d0,sub_zero]
    _ = _ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht]
      filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) t) hF.ae_hasDerivAt_integral,
        ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h hs
      have hs' : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hs
      have H : HasDerivAt (fun v => e v * G v) (e s * a * G s + e s * F s) s :=
        (hd s).mul (h hs' 0 left_mem_uIcc)
      rw [H.deriv]
      change e s * a * G s + e s * F s = e s * (F s + a * G s)
      ring

/-- Exponential reweighting on a finite time interval preserves Bochner L². -/
theorem memLp_exp_smul_on_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (a : ℝ) {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun s => Real.exp (a * s) • f s) 2 (volume.restrict (Ioc 0 T)) := by
  have ce : Continuous (fun s => Real.exp (a * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ce.continuousOn (s := Icc 0 T))
  refine (hf.norm.const_mul B).mono' (ce.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB s (Ioc_subset_Icc_self hs)) (norm_nonneg _)

/-- Exponential reweighting of a zero-trace Bochner primitive. -/
theorem exp_smul_bochner_primitive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (a : ℝ) (F : ℝ → H) {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    Real.exp (a * t) • (∫ s in 0..t, F s) =
      ∫ s in 0..t, Real.exp (a * s) • (F s + a • ∫ q in 0..s, F q) := by
  let P (s : ℝ) := ∫ q in 0..s, F q
  let e (s : ℝ) := Real.exp (a * s)
  have iP : IntervalIntegrable P volume 0 t :=
    (absolutelyContinuousOnInterval_bochnerPrimitive hF left_mem_uIcc).continuousOn.intervalIntegrable
  have cE : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have iR : IntervalIntegrable (fun s => e s • (F s + a • P s)) volume 0 t :=
    (hF.add (iP.smul a)).continuousOn_smul cE.continuousOn
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  have iLF : IntervalIntegrable (fun s => L (F s)) volume 0 t :=
    ⟨L.integrable_comp hF.1, L.integrable_comp hF.2⟩
  rw [map_smul, ← L.intervalIntegral_comp_comm hF, ← L.intervalIntegral_comp_comm iR]
  change e t * (∫ s in 0..t, L (F s)) = ∫ s in 0..t, L (e s • (F s + a • P s))
  rw [exp_mul_integral_primitive a (fun s => L (F s)) ht iLF]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ uIcc (0 : ℝ) t := hs
  have comm := L.intervalIntegral_comp_comm (hF.mono_set (uIcc_subset_uIcc_left hs'))
  simp only [map_smul, map_add, smul_eq_mul, e, P]
  rw [comm]


end DufetelleMath.Analysis
