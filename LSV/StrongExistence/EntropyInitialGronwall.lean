/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Energy
import LSV.GlobalDistributionBV
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Quantitative Gronwall for entropy inequalities with an initial boundary term. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace LSV

/-- A distributional upper bound with a specified initial entropy gives an
almost everywhere comparison with the integral of its right hand side. -/
theorem entropy_le_primitive_of_initial_test {T : ℝ} (hT : 0 < T)
    (E D : ℝ → ℝ) (E₀ : ℝ) (hE : Integrable E (activeTimeMeasure T))
    (hD : Integrable D (activeTimeMeasure T))
    (hw : ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Iio T → (∀ t, 0 ≤ β t) →
      -(∫ t, E t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)-E₀*β 0 ≤
        ∫ t, D t*β t ∂activeTimeMeasure T) :
    ∀ᵐ t ∂activeTimeMeasure T, E t ≤ E₀+(∫ s in 0..t, D s) := by
  let G := fun t => (Iic (0:ℝ)).indicator (fun _ => E₀) t+(Ioc 0 T).indicator E t
  let J := (Ioc (0:ℝ) T).indicator D
  have iJ : Integrable J volume := integrable_indicator_iff measurableSet_Ioc |>.mpr hD
  have iE : Integrable ((Ioc (0:ℝ) T).indicator E) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hE
  have iG (a b : ℝ) : IntegrableOn G (Icc a b) := by
    have ic : Integrable (fun _ : ℝ => E₀) (volume.restrict (Icc a b)) := integrable_const _
    exact (ic.indicator measurableSet_Iic).add iE.integrableOn
  have weak (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Ioo (-1) T)
      (hp : ∀ t, 0 ≤ β t) : -(∫ t, G t*deriv (β : ℝ → ℝ) t) ≤ ∫ t, J t*β t := by
    have hc := β.property.1.continuous_deriv (by simp : (1:ℕ∞) ≤ ∞)
    have hβ : HasCompactSupport (β : ℝ → ℝ) := β.property.2
    have ib : Integrable (deriv (β : ℝ → ℝ)) volume := hc.integrable_of_hasCompactSupport hβ.deriv
    obtain ⟨B,hB⟩ := hβ.deriv.isCompact.exists_bound_of_continuousOn
      (s := tsupport (deriv (β : ℝ → ℝ))) hc.continuousOn
    have hbound (t : ℝ) : ‖deriv (β : ℝ → ℝ) t‖ ≤ max B 0 := by
      by_cases ht : t ∈ tsupport (deriv (β : ℝ → ℝ))
      · exact (hB t ht).trans (le_max_left _ _)
      · rw [Function.notMem_support.mp (fun h => ht (subset_tsupport _ h)), norm_zero]
        exact le_max_right _ _
    have c₁ : Integrable ((Iic (0:ℝ)).indicator (fun t => E₀*deriv (β : ℝ → ℝ) t)) volume :=
      (ib.const_mul _).indicator measurableSet_Iic
    have c₂ : Integrable ((Ioc (0:ℝ) T).indicator (fun t => E t*deriv (β : ℝ → ℝ) t)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (hE.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hbound))
    have eg (t : ℝ) : G t*deriv (β : ℝ → ℝ) t =
        (Iic (0:ℝ)).indicator (fun t => E₀*deriv (β : ℝ → ℝ) t) t+
        (Ioc (0:ℝ) T).indicator (fun t => E t*deriv (β : ℝ → ℝ) t) t := by
      by_cases h : t ∈ Iic (0:ℝ) <;> by_cases h' : t ∈ Ioc 0 T <;> simp [G,h,h',add_mul]
    have ej (t : ℝ) : J t*β t = (Ioc (0:ℝ) T).indicator (fun t => D t*β t) t := by
      by_cases h : t ∈ Ioc 0 T <;> simp [J,h]
    simp_rw [eg,ej]
    rw [integral_add c₁ c₂,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioc,integral_const_mul,
      hβ.integral_Iic_deriv_eq (β.property.1.of_le (by simp)) 0]
    have h := hw β (hs.trans (fun _ h => h.2)) hp
    change -(E₀*β 0+(∫ t, E t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)) ≤
      ∫ t, D t*β t ∂activeTimeMeasure T
    linarith only [h]
  obtain ⟨H,he,_,_,h⟩ := distribution_entropy_global_BV G J (-1) T (by linarith)
    (fun a b _ _ _ => iG a b) (fun a b _ _ _ => iJ.intervalIntegrable) weak
  have hc : ∀ᵐ t ∂volume.restrict (Ioo (-1:ℝ) 0), G t = H t :=
    ae_restrict_of_ae_restrict_of_subset (show Ioo (-1:ℝ) 0 ⊆ Ioo (-1) T from fun t ht => ⟨ht.1,ht.2.trans hT⟩) he
  have hn : (volume.restrict (Ioo (-1:ℝ) 0)) ≠ 0 := by
    intro hz
    have hh := congrArg (fun μ : Measure ℝ => μ univ) hz
    simp [Measure.restrict_apply,Real.volume_Ioo] at hh
  have : (ae (volume.restrict (Ioo (-1:ℝ) 0))).NeBot := ae_neBot.mpr hn
  obtain ⟨a,ha,hae⟩ := ((ae_restrict_mem measurableSet_Ioo).and hc).exists
  have ea : G a = E₀ := by
    simp [G,indicator_of_mem (show a ∈ Iic (0:ℝ) from ha.2.le),
      indicator_of_notMem (show a ∉ Ioc 0 T from fun hb => not_lt_of_ge ha.2.le hb.1)]
  have he' : G =ᵐ[activeTimeMeasure T] H := by
    unfold activeTimeMeasure
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (show Ioo (0:ℝ) T ⊆ Ioo (-1) T from fun _ ht => ⟨(by linarith [ht.1]),ht.2⟩) he
  have ht' : ∀ᵐ t ∂activeTimeMeasure T, t ∈ Ioo (0:ℝ) T := by
    unfold activeTimeMeasure
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [he',ht'] with t ht ht'
  have et : G t = E t := by
    simp [G,indicator_of_notMem (show t ∉ Iic (0:ℝ) from not_le.mpr ht'.1),
      indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht'.1,ht'.2.le⟩)]
  have hh := h a ⟨ha.1,ha.2.trans hT⟩ t ⟨by linarith [ht'.1],ht'.2⟩ (ha.2.trans ht'.1).le
  rw [← hae,ea,← ht,et] at hh
  have ez : (∫ x in a..0, J x)=0 := by
    rw [intervalIntegral.integral_of_le ha.2.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact indicator_of_notMem (fun hy : x ∈ Ioc 0 T => not_lt_of_ge hx.2 hy.1) D
  have ee : (∫ x in 0..t, J x) = ∫ x in 0..t, D x := by
    rw [intervalIntegral.integral_of_le ht'.1.le,intervalIntegral.integral_of_le ht'.1.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) T := ⟨hx.1,hx.2.trans ht'.2.le⟩
    exact indicator_of_mem hx' _
  rw [← intervalIntegral.integral_add_adjacent_intervals (iJ.intervalIntegrable (a := a) (b := 0))
    (iJ.intervalIntegrable (a := 0) (b := t)),ez,zero_add,ee] at hh
  linarith

/-- Distributional Gronwall with an initial entropy term and an integrable
coefficient. The conclusion is valid for almost every positive time. -/
theorem entropy_gronwall_initial_trace {T : ℝ} (hT : 0 < T) (E k : ℝ → ℝ) (E₀ : ℝ)
    (hE : Integrable E (activeTimeMeasure T)) (hk : Integrable k (activeTimeMeasure T))
    (hprod : Integrable (fun t => k t*E t) (activeTimeMeasure T))
    (hk₀ : ∀ᵐ t ∂activeTimeMeasure T, 0 ≤ k t)
    (hw : ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Iio T → (∀ t, 0 ≤ β t) →
      -(∫ t, E t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)-E₀*β 0 ≤
        ∫ t, (k t*E t)*β t ∂activeTimeMeasure T) :
    ∀ᵐ t ∂activeTimeMeasure T, E t ≤ E₀*Real.exp (∫ s in 0..t, k s) := by
  let H := fun t => E₀+∫ s in 0..t, k s*E s
  have he : ∀ᵐ t ∂activeTimeMeasure T, E t ≤ H t := entropy_le_primitive_of_initial_test hT E _ E₀ hE hprod hw
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hprod
  have hk' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hk
  have hH : AbsolutelyContinuousOnInterval H 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => E₀) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hd : ∀ᵐ t ∂activeTimeMeasure T, deriv H t ≤ k t*H t := by
    filter_upwards [he,hk₀,ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with t he hkn ht hd
    have ht' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le,ht.2⟩
    rw [((hd ht' 0 left_mem_uIcc).const_add E₀).deriv]
    exact mul_le_mul_of_nonneg_left he hkn
  have hb := CommonMarginal.energy_le_of_differential_bound hT.le H k hH hk' hd
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t ht htm
  exact ht.trans (by simpa only [H,intervalIntegral.integral_same,add_zero] using hb t ⟨htm.1.le,htm.2⟩)

/-- The positive-time comparison bounds imply zero relative entropy
when the restart entropies tend to zero and the comparison coefficient
is integrable down to time zero, as in Remark 15.16. -/
theorem entropy_zero_of_restarts {T : ℝ} (hT : 0 < T)
    (R k : ℝ → ℝ) (δ : ℕ → ℝ) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hr : Tendsto (fun n => R (δ n)) atTop (𝓝 0))
    (hk : Integrable k (activeTimeMeasure T)) (hk₀ : 0 ≤ᵐ[activeTimeMeasure T] k)
    (hr₀ : 0 ≤ᵐ[activeTimeMeasure T] R)
    (h : ∀ n, ∀ᵐ t ∂activeTimeMeasure T, δ n ≤ t → R t ≤ R (δ n)*Real.exp (∫ s in δ n..t, k s)) :
    R =ᵐ[activeTimeMeasure T] fun _ => 0 := by
  let C := Real.exp (∫ s in 0..T, k s)
  have hc : Tendsto (fun n => |R (δ n)| * C) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using hr.abs.mul_const C
  have ki := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hk
  filter_upwards [ae_all_iff.2 h,hr₀,ae_restrict_mem measurableSet_Ioc] with t ht ht₀ htT
  apply le_antisymm _ ht₀
  apply ge_of_tendsto hc
  filter_upwards [hδ.eventually (gt_mem_nhds htT.1)] with n hn
  have e := intervalIntegral.integral_mono_interval (hδ₀ n) hn.le htT.2 hk₀ ki
  exact (ht n hn.le).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (abs_nonneg _)))

end LSV
