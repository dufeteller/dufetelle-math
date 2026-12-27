/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveScoreAssembly
import LSV.PositiveFactor.Scaffold.PeriodicEntropyBridge
import LSV.PositiveFactor.Scaffold.PriceSourceBridge

/-! assemble actual integrated source tails, with the primitive H bound and ellX identity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.periodic_source_budgets (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected law I hDer n).curve.density w
        ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < a.T) :
    let G := F.selected law I hDer
    ∃ C Q R : ℝ, 0 ≤ C ∧ 0 < Q ∧ 0 ≤ R ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
        let S := F.systems k
        let L := F.limit k
        (∀ᵐ t ∂activeTimeMeasure a.T, -C ≤ S.limitConditionalEntropy L t) ∧
        (∀ᵐ t ∂activeTimeMeasure a.T,
          (∫ z, L.density (t,z)/(g.timeEta (t,z.2))^2
            ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ Q) ∧
        (∫ t in (δ/2)..a.T, |S.limitEntropySource L t|) ≤ R := by
  intro G
  let s := δ/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsT : s < a.T := by dsimp [s]; linarith
  obtain ⟨C,hC,hc⟩ := F.periodic_entropy_floor law I hDer
  obtain ⟨Q,hQ,hq⟩ := F.periodic_rectangle_inverse_factor law I hDer
  let H := H₀+1
  have hH : 0 ≤ H := by dsimp [H]; linarith
  obtain ⟨J,hJ,hJtail⟩ := F.periodic_J_tail law I hDer s hs hsT
  let R := (2*H+(a.T-s)*J/2+1/2)/(1-P.rhoStar)
  have hgap : 0 < 1-P.rhoStar := sub_pos.mpr P.rhoStar_lt_one
  have hRJ : 0 ≤ (a.T-s)*J := mul_nonneg (sub_nonneg.mpr hsT.le) hJ
  refine ⟨C,Q,R,hC,hQ,by dsimp [R]; positivity,?_⟩
  intro n c d F
  obtain ⟨jc,hjc⟩ := hc n
  obtain ⟨jq,hjq⟩ := hq n
  obtain ⟨jH,hjH⟩ := positive_torus_H_budget_tail c
    (positive_clipped_gaussian law I.factor_pos n) (hDer n) H₀ (hHprim n)
  obtain ⟨jJ,hjJ⟩ := hJtail n
  have hval : ∀ k w, originalLocalVarianceApproximation a.T d.amin k d.a w ≤ a.amax := by
    obtain ⟨_,_,hv,_,_⟩ := originalLocalVarianceApproximation_properties
      a.T a.amin a.amax a.K a.amin_pos a.amin_le_amax a.K_nonneg a.a a.D a.DD
      a.measurable_a a.measurable_D a.measurable_DD a.bounds a.derivative_bounds a.weak
    exact fun k w => (hv k w).2
  have hXt := positive_torus_Hx_tendsto c (positive_clipped_gaussian law I.factor_pos n)
    (hDer n) (hXzero n) a.amax (a.amin_pos.le.trans a.amin_le_amax) hval
  have hXe := eventual_integral_upper _ 0 0 le_rfl hXt
  obtain ⟨jX,hjX⟩ := eventually_atTop.1 hXe
  let j₀ := max (max jc jq) (max jH (max jJ jX))
  refine ⟨j₀,?_⟩
  intro j hj k g S L
  have hc' : jc ≤ j := (le_max_left jc jq).trans ((le_max_left _ _).trans hj)
  have hq' : jq ≤ j := (le_max_right jc jq).trans ((le_max_left _ _).trans hj)
  have hH' : jH ≤ j := (le_max_left jH _).trans ((le_max_right _ _).trans hj)
  have hJJ : max jJ jX ≤ j := (le_max_right jH _).trans ((le_max_right _ _).trans hj)
  have hJ' : jJ ≤ j := (le_max_left jJ jX).trans hJJ
  have hX' : jX ≤ j := (le_max_right jJ jX).trans hJJ
  have he : activeTimeMeasure a.T = compactTimeMeasure a.T := restrict_Ioc_eq_restrict_Icc
  refine ⟨he.symm ▸ hjc j hc', he.symm ▸ hjq j hq',?_⟩
  let hg := d.classicalScalarCurve_profile a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  have hTg : g.T = a.T := rfl
  have hgρ : g.rhoStar = P.rhoStar := rfl
  have hsTg : s < g.T := hTg ▸ hsT
  have hsub : Ioc s g.T ⊆ Ioc 0 g.T := fun t ht => ⟨hs.trans ht.1,ht.2⟩
  have hnon := S.actual_entropy_sources_nonnegative hg L
  have hHbound : (∫ t in s..g.T,S.limitEntropyHSource L t) ≤ H := by
    rw [intervalIntegral.integral_of_le hsTg.le]
    apply le_trans (setIntegral_mono_set
      ((S.actual_entropyH_source_time_L1 hg L).1.restrict (s:=Ioc 0 g.T))
      (hnon.mono (fun _ ht => ht.1)) (Eventually.of_forall hsub))
    change (∫ t, S.limitEntropyHSource L t ∂activeTimeMeasure g.T) ≤ H
    rw [hTg,he]
    exact hjH j hH'
  have hJbound : (∫ t in s..g.T,S.limitEntropyJSource L t) ≤ (a.T-s)*J := by
    have hi := active_time_intervalIntegrable (S.actual_entropyJ_source_time_L1 hg L).1
      s g.T hs hsTg.le le_rfl
    have hjb : ∀ᵐ t ∂volume.restrict (Ioc s g.T), S.limitEntropyJSource L t ≤ J := by
      rw [hTg]
      exact hjJ j hJ'
    rw [restrict_Ioc_eq_restrict_Icc] at hjb
    have hb := intervalIntegral.integral_mono_ae_restrict hsTg.le hi
      (intervalIntegrable_const (c := J)) hjb
    simpa only [intervalIntegral.integral_const,smul_eq_mul,hTg] using hb
  have hXbound : (∫ t in s..g.T,S.limitEntropyHxSource L t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hsTg.le]
    apply le_trans (setIntegral_mono_set (S.actual_entropyHx_source_time_L1 hg L).1
      (hnon.mono (fun _ ht => ht.2.2.1)) (Eventually.of_forall hsub))
    have hx := hjX j hX'
    rw [zero_add] at hx
    exact hx
  have htotal := actual_integrated_source_budget S hg L s H ((a.T-s)*J) 1
    hs hsTg hHbound hJbound hXbound
  rw [hTg,hgρ] at htotal
  exact htotal

end
end LSV.PositiveFactor.Scaffold
