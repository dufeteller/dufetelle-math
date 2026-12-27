/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.RootGradients

/-! The two fixed-index derivative transfers in RootGradients are private,
but their statements contain no CIR parameters. The proofs below retain
the actual periodic subsequence, without changing the existing file. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston OriginalLSVCoefficientValues HestonPreparation

theorem positive_selected_root_derivative
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (μ : ProbabilityMeasure (ℝ×ℝ)) (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) μ)
    (r δ : ℝ) (hr : 1 < r) (hδ : 0 < δ) (hδT : δ < d.T)
    (v : ℝ×ℝ) (hv : v = (1,0) ∨ v = (0,1))
    (D : ℕ → ℝ×(ℝ×ℝ)→ℝ)
    (hD : ∀ k, let g := d.classicalScalarCurve hT k 1 (by norm_num) μ
      let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
      MemLp (D k) (ENNReal.ofReal r) (activeRectMeasure d.T g.initial.Lx g.initial.Ly) ∧
        HasPeriodicSpaceTimeWeakDerivative d.T g.initial.Lx g.initial.Ly
          (fun w => ((F.limit k).density w)^(1/r)) (D k) v)
    (E : ℝ) (hE : 0 ≤ E) (j₀ : ℕ)
    (hbound : ∀ j ≥ j₀, let k := Q.subsequence j
      let g := d.classicalScalarCurve hT k 1 (by norm_num) μ
      (∫ t in δ..d.T, ∫ z, |D k (t,z)|^r ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ E) :
    ∃ G : RootDerivative d.T δ r Q.density v,
      (∫ w, |G.field w|^r ∂(volume.restrict (Icc δ d.T)).prod volume) ≤ E := by
  let κ := volume.restrict (Icc δ d.T)
  let ν := (compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ d.T ⊆ Ioc 0 d.T := fun t ht => ⟨hδ.trans_le ht.1,ht.2⟩
  have hsub' : Icc δ d.T ⊆ Icc 0 d.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ ≤ activeTimeMeasure d.T := Measure.restrict_mono hsub le_rfl
  have hμ : κ.prod volume ≤ ν :=
    Measure.prod_mono (Measure.restrict_mono hsub' le_rfl) le_rfl
  let k := fun j => Q.subsequence (j+j₀)
  have hk : Tendsto k atTop atTop := Q.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  let g := fun j => d.classicalScalarCurve hT (k j) 1 (by norm_num) μ
  let pn := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num) μ (k j)
  let gn := fun j => centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly (D (k j))
  have hpn (j : ℕ) : Integrable (pn j) ν :=
    d.periodicEntropyFamilyDensity_integrable hT 1 (by norm_num) μ (k j)
  have hpt : Tendsto (fun j => ∫ w, |pn j w-Q.density w| ∂ν) atTop (𝓝 0) :=
    Q.strong_density.comp (tendsto_add_atTop_nat j₀)
  have hLp (j : ℕ) : MemLp (D (k j)) (ENNReal.ofReal r)
      (κ.prod (rectangleMeasure (g j).initial.Lx (g j).initial.Ly)) :=
    (hD (k j)).1.mono_measure (Measure.prod_mono hκ le_rfl)
  have hcenter (j : ℕ) := centered_root_gradient_memLp κ (g j).initial.Lx (g j).initial.Ly r
    (D (k j)) (hLp j) (by linarith)
  have hgi (j : ℕ) : (∫ w, |gn j w|^r ∂κ.prod volume) ≤ E := by
    change (∫ w, |centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly (D (k j)) w|^r
      ∂κ.prod volume) ≤ E
    rw [(hcenter j).2, integral_prod _ (integrable_abs_rpow_of_memLp (by linarith) (hLp j))]
    have hcc : κ = volume.restrict (Ioc δ d.T) :=
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
    rw [hcc, ← intervalIntegral.integral_of_le hδT.le]
    exact hbound (j+j₀) (Nat.le_add_left _ _)
  have hw (φ : smoothCompactSpaceTimeTests) : ∀ᶠ j in atTop,
      (∫ w,gn j w*φ w ∂κ.prod volume) =
        -(∫ w,(pn j w)^(1/r)*spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume) := by
    filter_upwards [hk.eventually (compact_spaceTime_test_eventually_interior φ)] with j hj
    let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
    let L := F.limit (k j)
    have hLx : 0 < (g j).initial.Lx := (g j).initial.hLx
    have hLy : 0 < (g j).initial.Ly := (g j).initial.hLy
    have hs : ∀ w ∈ tsupport (φ : ℝ×(ℝ×ℝ)→ℝ),
        w.2+((g j).initial.Lx/2,(g j).initial.Ly/2) ∈
          Ioo 0 (g j).initial.Lx ×ˢ Ioo 0 (g j).initial.Ly := by
      intro w hm
      change w.2+((2*driftTorusRadius (k j))/2,(2*driftTorusRadius (k j))/2) ∈
        Ioo 0 (2*driftTorusRadius (k j)) ×ˢ Ioo 0 (2*driftTorusRadius (k j))
      simpa only [show (2*driftTorusRadius (k j))/2 = driftTorusRadius (k j) by ring] using hj w hm
    have hh := centered_periodic_weak_test d.T _ _ hLx hLy
      (fun w => (L.density w)^(1/r)) (D (k j)) v hv (hD (k j)).2 κ hκ φ hs
    have he (w : ℝ×(ℝ×ℝ)) :
        centeredSpaceTimeField (g j).initial.Lx (g j).initial.Ly
          (fun w => (L.density w)^(1/r)) w = (pn j w)^(1/r) := by
      rw [centered_root_eq _ _ _ _ (by positivity)]
      change _ = ((F.systems (k j)).centeredDensity L w)^(1/r)
      rw [(F.systems (k j)).centeredDensity_eq_centeredSpaceTimeField]
    simpa only [gn, he] using hh
  obtain ⟨_,_,G,hG,hGLp,_,hGE,hGw,hfib⟩ := spaceTime_density_root_gradient_limit κ pn Q.density
    (fun j => (hpn j).mono_measure hμ) (Q.integrable.mono_measure hμ)
    (fun j => ae_mono hμ (d.periodicEntropyFamilyDensity_nonnegative hT 1 (by norm_num) μ (k j)))
    (ae_of_all _ Q.nonnegative) (strong_L1_tendsto_mono_measure hμ pn Q.density hpn Q.integrable hpt)
    r hr v gn (fun j => (hcenter j).1) E hE hgi hw
  exact ⟨⟨G,hG,hGLp,hGw,hfib⟩,hGE⟩

theorem positive_selected_factor_derivative
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (μ : ProbabilityMeasure (ℝ×ℝ))
    (hμ : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2)) (μ : Measure (ℝ×ℝ)))
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) μ)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < d.T) (B : ℝ)
    (hB : ∀ᶠ j in atTop,
      let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
      (∫ t in δ..d.T, (F.dissipation (Q.subsequence j)).timeEnergy t) ≤ B) :
    let c := fun w => (d.eta (w.1,w.2.2))⁻¹^2*Q.density w
    ∃ G : FactorDerivative d.T δ Q.density c,
      (∫ w, (G.field w)^2/c w ∂(volume.restrict (Icc δ d.T)).prod volume) ≤ B := by
  intro c
  let ν := (compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let m := (volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ d.T ⊆ Icc 0 d.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hm : m ≤ ν := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  let F := d.periodicEntropyFamily hT 1 (by norm_num) μ
  let R := fun j => F.dissipation (Q.subsequence j)
  let pn := fun j => d.periodicEntropyFamilyDensity hT 1 (by norm_num) μ (Q.subsequence j)
  let Dn := fun j => d.periodicEntropyFamilyFactorDerivative hT 1 (by norm_num) μ (Q.subsequence j)
  let cn := fun j w => (d.centeredPrimitiveWeight 2 (Q.subsequence j) w)^2*pn j w
  have hweight (j : ℕ) (w : ℝ×(ℝ×ℝ)) : (R j).centeredFactorInverseDensity w = cn j w :=
    d.periodicEntropyFamily_factor_weight hT 1 (by norm_num) μ (Q.subsequence j) w
  have hpn (j : ℕ) : Integrable (pn j) ν :=
    d.periodicEntropyFamilyDensity_integrable hT 1 (by norm_num) μ (Q.subsequence j)
  obtain ⟨hci,hcni,hct⟩ := d.periodicEntropyFamily_weighted_products_tendsto
    hT 1 (by norm_num) μ hμ Q.subsequence Q.strictMono Q.density Q.integrable Q.strong_density 2 2
  have hen (j : ℕ) := (R j).centered_factor_energy
    (d.classicalScalarCurve_profile hT (Q.subsequence j) 1 (by norm_num) μ) δ hδ hδT
  have ht (φ : smoothCompactSpaceTimeTests) := Q.strictMono.tendsto_atTop.eventually
    (d.periodicEntropyFamily_factor_test_eventually hT 1 (by norm_num) μ δ hδ φ)
  apply factor_derivative_limit d.T δ pn cn Dn Q.density c
    (fun j => (hpn j).mono_measure hm) (fun j => (hcni j).mono_measure hm)
    (fun j => (hen j).1) (Q.integrable.mono_measure hm) (hci.mono_measure hm)
    (ae_of_all _ (fun w => mul_nonneg (sq_nonneg _) (Q.nonnegative w)))
    (fun j => by simp only [← hweight j]; exact (hen j).2.2.1)
    (fun j => ae_of_all _ (fun w hz => (R j).centeredFactorInverseDensity_zero w ((hweight j w).trans hz)))
    (fun j => by simp only [← hweight j]; exact (hen j).2.2.2.1) B
    (hB.mono (fun j hj => by simp only [← hweight j]; exact (hen j).2.2.2.2.trans hj)) ht
    (strong_L1_tendsto_mono_measure hm pn Q.density hpn Q.integrable Q.strong_density)
    (strong_L1_tendsto_mono_measure hm cn c hcni hci hct)


end
end LSV.PositiveFactor.Scaffold
