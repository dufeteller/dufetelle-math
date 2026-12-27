/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.VolterraComparison
import LSV.Core
import LSV.ScalarPathBracketTime
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Quadratic comparison for factor equations on a compact stopping region. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace LSV

/-- A square-integrable stopped drift and a compensated martingale
difference give the usual Lipschitz uniqueness estimate. The two bounds
are applied to the stopped difference evaluated at the same time. -/
theorem stopped_lipschitz_factor_difference_zero
    {T : ℝ} (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (D : Ω → C(Icc (0 : ℝ) T, ℝ)) (hD : Measurable D)
    (N : Icc (0 : ℝ) T → Ω → ℝ)
    (g q : ℝ → Ω → ℝ) (hg : Measurable (fun w : ℝ × Ω => g w.1 w.2))
    (hq : Measurable (fun w : ℝ × Ω => q w.1 w.2))
    (hN : Martingale (fun t ω => (N t ω)^2 - ∫ s in Ioc 0 t.val, q s ω) ℱ μ)
    (hN₀ : ∀ᵐ ω ∂μ, N ⟨0, le_rfl, hT⟩ ω = 0)
    (hEq : ∀ᵐ ω ∂μ, ∀ t, D ω t = N t ω + ∫ s in Ioc 0 t.val, g s ω)
    (R L K : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hbounded : ∀ᵐ ω ∂μ, ∀ t, |D ω t| ≤ R)
    (hbound : ∀ᵐ w : ℝ × Ω ∂(volume.restrict (Ioc 0 T)).prod μ,
      let x := D w.2 (scalarTimeClamp T hT w.1)
      (g w.1 w.2)^2 ≤ L * x^2 ∧ 0 ≤ q w.1 w.2 ∧ q w.1 w.2 ≤ K * x^2) :
    ∀ᵐ ω ∂μ, ∀ t, D ω t = 0 := by
  let z : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let d := fun (t : ℝ) ω => D ω (scalarTimeClamp T hT t)
  let f := fun t => ∫ ω, (d t ω)^2 ∂μ
  have hd : Measurable (fun w : ℝ × Ω => d w.1 w.2) := by
    have H : Continuous (fun w : C(Icc (0 : ℝ) T, ℝ) × Icc (0 : ℝ) T => w.1 w.2) := by fun_prop
    exact H.measurable.comp ((hD.comp measurable_snd).prodMk
      ((scalarTimeClamp T hT).continuous.measurable.comp measurable_fst))
  have hdsq t : Measurable (fun ω => (d t ω)^2) :=
    (hd.comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hf : Measurable f := (hd.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hd₀ (s : ℝ) : ∀ᵐ ω ∂μ, (d s ω)^2 ≤ R^2 := hbounded.mono (fun ω h =>
    by rw [← sq_abs (d s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (h _) 2)
  have hdi (s : ℝ) : Integrable (fun ω => (d s ω)^2) μ :=
    (integrable_const (R^2)).mono' (hdsq s).aestronglyMeasurable
      ((hd₀ s).mono fun _ h => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hf₀ (s : ℝ) : 0 ≤ f s := integral_nonneg (fun _ => sq_nonneg _)
  have hfR (s : ℝ) : f s ≤ R^2 := by
    have h := integral_mono_ae (hdi s) (integrable_const (R^2)) (hd₀ s)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hdB : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, (d w.1 w.2)^2 ≤ R^2 := by
    have hp : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × Ω → Ω) (ν.prod μ) μ :=
      Measure.quasiMeasurePreserving_snd
    have hh := hp.ae hbounded
    exact hh.mono (fun w h => by rw [← sq_abs (d w.1 w.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (h _) 2)
  have hiD : Integrable (fun w : ℝ × Ω => (d w.1 w.2)^2) (ν.prod μ) :=
    (integrable_const (R^2)).mono' (hd.pow_const 2).aestronglyMeasurable
      (hdB.mono (fun _ h => by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  have hiq : Integrable (fun w : ℝ × Ω => q w.1 w.2) (ν.prod μ) :=
    (hiD.const_mul K).mono' hq.aestronglyMeasurable
      (hbound.mono (fun _ ⟨_,h₀,h⟩ => by rwa [Real.norm_of_nonneg h₀]))
  have hig2 : Integrable (fun w : ℝ × Ω => (g w.1 w.2)^2) (ν.prod μ) :=
    (hiD.const_mul L).mono' (hg.pow_const 2).aestronglyMeasurable
      (hbound.mono (fun _ ⟨h,_,_⟩ => by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  have hig : Integrable (fun w : ℝ × Ω => g w.1 w.2) (ν.prod μ) := by
    apply ((integrable_const (1 : ℝ)).add hig2).mono' hg.aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖g w.1 w.2‖ ≤ 1 + (g w.1 w.2)^2
    rw [Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|g w.1 w.2| - 1), sq_abs (g w.1 w.2), abs_nonneg (g w.1 w.2)]
  have he (t : Icc (0 : ℝ) T) : scalarTimeClamp T hT t.val = t :=
    Subtype.ext (scalarTimeClamp_value T hT t.val t.property)
  have hineq (t : Icc (0 : ℝ) T) : f t.val ≤ ∫ s in Ioc 0 t.val, (2 * T * L + 2 * K) * f s := by
    let νt := (volume : Measure ℝ).restrict (Ioc 0 t.val)
    have hle : νt.prod μ ≤ ν.prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl) le_rfl
    have hqIt := hiq.mono_measure hle
    have hgi := hig.mono_measure hle
    have hg2i := hig2.mono_measure hle
    have hDt := hiD.mono_measure hle
    have hpathA : ∀ᵐ ω ∂μ, (∫ s, g s ω ∂νt)^2 ≤ t.val * (∫ s, (g s ω)^2 ∂νt) := by
      filter_upwards [hgi.prod_left_ae, hg2i.prod_left_ae] with ω hw hw2
      have hh := weighted_cauchy_schwarz (μ := νt) (fun _ => 1) (g · ω) (fun _ => 1)
        (ae_of_all _ (fun _ => zero_le_one))
        (by simpa only [one_mul] using hw2)
        (by simpa only [one_mul,mul_one] using hw)
        (by simp)
      simpa only [νt,one_mul,mul_one,one_pow,integral_const,measureReal_def,
        Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal t.property.1,
        smul_eq_mul,mul_comm] using hh
    have hA2i : Integrable (fun ω => (∫ s, g s ω ∂νt)^2) μ := by
      have hA := hg2i.integral_prod_right.const_mul t.val
      refine hA.mono' (hgi.integral_prod_right.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hpathA] with ω hw
      change ‖(∫ s, g s ω ∂νt)^2‖ ≤ _
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hA : (∫ ω, (∫ s, g s ω ∂νt)^2 ∂μ) ≤ T * L * ∫ s, f s ∂νt := by
      have ha := integral_mono_ae hA2i (hg2i.integral_prod_right.const_mul t.val) hpathA
      rw [integral_const_mul, ← integral_prod_symm _ hg2i] at ha
      have hgE := integral_mono_ae hg2i (hDt.const_mul L)
        ((hbound.filter_mono (ae_mono hle)).mono (fun _ h => h.1))
      rw [integral_const_mul, integral_prod _ hDt] at hgE
      exact ha.trans ((mul_le_mul t.property.2 hgE (integral_nonneg (fun _ => sq_nonneg _))
        (show 0 ≤ T from hT)).trans_eq (mul_assoc _ _ _).symm)
    have hN2i : Integrable (fun ω => (N t ω)^2) μ := by
      have h := (hN.integrable t).add hqIt.integral_prod_right
      convert h using 1
      ext ω
      change (N t ω)^2 = (N t ω)^2 - (∫ s, q s ω ∂νt) + ∫ s, q s ω ∂νt
      ring
    have hN2 : (∫ ω, (N t ω)^2 ∂μ) ≤ K * ∫ s, f s ∂νt := by
      have h := integral_congr_ae (hN.condExp_ae_eq (show z ≤ t from t.property.1))
      rw [integral_condExp (ℱ.le z)] at h
      have hz : (∫ ω, (N z ω)^2 - (∫ s in Ioc 0 z.val, q s ω) ∂μ) = 0 := by
        calc
          _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hN₀] with ω hw
            have he : N z ω = 0 := hw
            simp [he,z]
          _ = 0 := integral_zero _ _
      rw [hz, integral_sub hN2i hqIt.integral_prod_right, sub_eq_zero] at h
      rw [h, ← integral_prod_symm _ hqIt]
      have hKq := integral_mono_ae hqIt (hDt.const_mul K)
        ((hbound.filter_mono (ae_mono hle)).mono (fun _ h => h.2.2))
      rwa [integral_const_mul, integral_prod _ hDt] at hKq
    have hE := integral_mono_ae (hdi t.val) ((hN2i.const_mul 2).add (hA2i.const_mul 2)) (by
      filter_upwards [hEq] with ω h
      change (D ω (scalarTimeClamp T hT t.val))^2 ≤ 2 * (N t ω)^2 + 2 * (∫ s, g s ω ∂νt)^2
      rw [he, h t]
      nlinarith only [sq_nonneg (N t ω - ∫ s, g s ω ∂νt)])
    simp only [Pi.add_apply] at hE
    rw [integral_add (hN2i.const_mul 2) (hA2i.const_mul 2), integral_const_mul, integral_const_mul] at hE
    rw [integral_const_mul]
    exact hE.trans ((add_le_add (mul_le_mul_of_nonneg_left hN2 (by norm_num))
      (mul_le_mul_of_nonneg_left hA (by norm_num))).trans_eq (by ring))
  have hz : ∀ t ∈ Icc 0 T, f t = 0 := by
    apply volterra_fractional_power_zero f T (2 * T * L + 2 * K) 0 (by norm_num) hT (by positivity)
      hf (fun t _ => hf₀ t) ⟨R^2, fun _ ⟨t,_,ht⟩ => ht ▸ hfR t⟩
    intro t ht
    simpa only [neg_zero,Real.rpow_zero,mul_one,intervalIntegral.integral_of_le ht.1] using hineq ⟨t,ht⟩
  have hzero (t : Icc (0 : ℝ) T) : ∀ᵐ ω ∂μ, D ω t = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω => sq_nonneg (d t.val ω))) (hdi t.val)).mp
      (hz t.val t.property)
    exact h.mono (fun ω hw => by
      change (D ω (scalarTimeClamp T hT t.val))^2 = 0 at hw
      rw [he] at hw
      exact eq_zero_of_pow_eq_zero hw)
  obtain ⟨S,hS,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable S := hS.to_subtype
  filter_upwards [ae_all_iff.2 (fun t : S => hzero t.val)] with ω hw t
  exact (show EqOn (D ω) (fun _ => 0) S from fun s hs => hw ⟨s,hs⟩).closure
    (D ω).continuous continuous_const (hSd t)

end LSV
