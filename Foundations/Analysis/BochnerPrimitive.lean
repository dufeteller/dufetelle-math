import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Absolute continuity and the energy identity for Bochner primitives. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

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

end DufetelleMath.Analysis
