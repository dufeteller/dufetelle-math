/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakTorusEntropySlicing

/-! Space-time periodic tests determine the signed fields in the
conditional entropy limit. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- Smooth periodic tests separate integrable fields on the active
space-time rectangle. The factor tests are made simultaneous using
the separable family already used for the weak derivative slices. -/
theorem periodic_space_time_pairings_separate (T Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (H : ℝ × (ℝ × ℝ) → ℝ) (hi : Integrable H (activeRectMeasure T Lx Ly))
    (h : ∀ φ : periodicSpaceTimeTests Lx Ly,
      (∫ w, H w*φ w ∂activeRectMeasure T Lx Ly)=0) :
    H =ᵐ[activeRectMeasure T Lx Ly] 0 := by
  let μ := activePriceMeasure T Lx
  let ν := (volume : Measure ℝ).restrict (Icc 0 Ly)
  let V := fun w : (ℝ × ℝ) × ℝ => H (w.1.1,(w.1.2,w.2))
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  have hV : Integrable V (μ.prod ν) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hi
  have hp (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hpG : Function.Periodic G Ly) :
      ∀ᵐ tx ∂μ, (∫ y in Icc 0 Ly, V (tx,y)*G y)=0 := by
    refine periodic_price_pairings_separate T Lx hx _ (factor_fibre_pairing_integrable T Lx Ly H hi G
      hG.continuous) ?_
    intro F hF hpF
    rw [factor_fibre_pairing_test_integral T Lx Ly H hi F G hF.continuous hG.continuous]
    exact h (weakFactorTensorTest Lx Ly F G hF hG hpF hpG)
  have hc : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 Ly →
      ∀ᵐ tx ∂μ, (∫ y, V (tx,y)*φ y)=0 := by
    intro φ hφ
    obtain ⟨G,hG,hpG,he⟩ := smooth_periodic_coordinate_extension
      (φ : ℝ → ℝ) φ.property.1 φ.property.2 (ContinuousLinearMap.id ℝ ℝ) 1 rfl Ly hy hφ
    have hg : Function.Periodic G Ly := fun y => by simpa using hpG y
    filter_upwards [hp G hG hg] with tx ht
    rw [← ht]
    calc
      _ = ∫ y in Icc 0 Ly, V (tx,y)*φ y := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy'
        have hz : φ y=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hy' (Ioo_subset_Icc_self (hφ h)))
        rw [hz,mul_zero]
      _ = _ := setIntegral_congr_fun measurableSet_Icc (fun y hy' => by
        rw [(he y hy').eq_of_nhds])
  have hall := weak_fibre_tests_common_ae (fun _ => 0) V Ly (integrable_const 0) hV (by
    intro φ hφ
    simpa only [zero_mul,integral_zero,neg_zero,eq_comm] using hc φ hφ)
  have hz : ∀ᵐ tx ∂μ, ∀ᵐ y ∂ν, V (tx,y)=0 := by
    filter_upwards [hV.prod_right_ae,hall] with tx htx htest
    have he := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (htx.locallyIntegrable.locallyIntegrableOn (Ioo 0 Ly)) (fun φ hφ hK hh => ?_)
    · have hmem : ∀ᵐ y ∂ν, y ∈ Ioo 0 Ly := by
        unfold ν
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [he,hmem] with y he hy'
      exact he hy'
    · have hh' := htest ⟨φ,hφ,hK⟩ hh
      simp only [zero_mul,integral_zero,neg_zero] at hh'
      simp only [smul_eq_mul,mul_comm (φ _) (V _)]
      refine Eq.trans ?_ hh'.symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy'
      have hz : φ y=0 := image_eq_zero_of_notMem_tsupport (fun h => hy' (Ioo_subset_Icc_self (hh h)))
      simp [hz]
  have hnorm : (∫ w, |V w| ∂μ.prod ν)=0 := by
    rw [integral_prod _ hV.abs, ← integral_zero (G := ℝ) (μ := μ)]
    apply integral_congr_ae
    filter_upwards [hz] with tx ht
    rw [← integral_zero (G := ℝ) (μ := ν)]
    exact integral_congr_ae (ht.mono (fun _ hy => abs_eq_zero.mpr hy))
  have hz' : V =ᵐ[μ.prod ν] 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hV.abs).mp hnorm
    exact hh.mono (fun _ hx => abs_eq_zero.mp hx)
  exact (hm.symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae hz'

end LSV
