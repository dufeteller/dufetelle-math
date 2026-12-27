/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveSourceAssembly
import LSV.Classical.ActualUniformEntropyFromBudgets
import LSV.Classical.WeakEntropyCoercivity

/-! same periodic dissipation and uniform energy, with primitive H and ellX still explicit premises. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.periodic_energy_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected law I hDer n).curve.density w
        ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < a.T) :
    let G := F.selected law I hDer
    ∃ C U B : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let S := F.systems k
        let L := F.limit k
        let r := F.dissipation k
        (∫ t in δ..a.T, r.timeEnergy t) ≤ B ∧
        ∃ (H : ℝ → ℝ) (H_T : ℝ),
          S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 a.T)] H ∧
          LocallyBoundedVariationOn H (Ioo 0 a.T) ∧
          (∀ t ∈ Ioo 0 a.T, ContinuousWithinAt H (Ici t) t) ∧
          Tendsto H (𝓝[<] a.T) (𝓝 H_T) ∧
          (∀ t ∈ Ico δ a.T, -C ≤ H t ∧ H t ≤ U) ∧
          -C ≤ H_T ∧ H_T ≤ U := by
  intro G
  obtain ⟨C,Q,R,hC,hQ,hR,hbudgets⟩ :=
    F.periodic_source_budgets law I hDer H₀ hH₀ hHprim hXzero δ hδ hδT
  let c₀ := (1-P.rhoStar)/8
  let Θ := max (Real.log 2) (-1/2*Real.log (2*(c₀/(4*Q))*(δ-δ/2)))
  let U := 2*R+Θ
  let B := max 0 ((U+C)/c₀)
  have hc : 0 < c₀ := div_pos (sub_pos.mpr P.rhoStar_lt_one) (by norm_num)
  have hΘ : 0 ≤ Θ := (Real.log_nonneg (by norm_num)).trans (le_max_left _ _)
  have hU : 0 ≤ U := by dsimp [U]; linarith
  refine ⟨C,U,B,hC,hU,le_max_left _ _,?_⟩
  intro n c d F
  obtain ⟨j₀,hj⟩ := hbudgets n
  refine ⟨j₀,?_⟩
  intro j hj₀ k S L r
  let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  let hg := d.classicalScalarCurve_profile a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  obtain ⟨hl,hm,hs⟩ := hj j hj₀
  have hLy : 1 ≤ g.initial.Ly := by
    change 1 ≤ 2*driftTorusRadius k
    unfold driftTorusRadius
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsub : Icc (δ/2) δ ⊆ Ioc 0 a.T := fun t ht =>
    ⟨(show 0<δ/2 by positivity).trans_le ht.1,ht.2.trans hδT.le⟩
  have hco := r.actual_weak_entropy_threshold_coercivity hg hLy
  have hthreshold : ∀ᵐ t ∂volume.restrict (Icc (δ/2) δ),
      Real.log 2 ≤ S.limitConditionalEntropy L t →
        Real.exp (2*S.limitConditionalEntropy L t) ≤ 4*Q*r.timeEnergy t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm,
      ae_restrict_of_ae_restrict_of_subset hsub hco] with t hmt ht
    exact ht Q hmt
  have hl' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hl
  obtain ⟨H,H_T,he,hBV,hr,ht,hb,hTL,hTU,hE⟩ :=
    r.actual_uniform_entropy_energy_of_budgets hg δ C Q R hδ hδT hQ hl' hthreshold hs
  refine ⟨?_,H,H_T,he,hBV,hr,ht,hb,hTL,hTU⟩
  apply le_trans _ (le_max_right 0 ((U+C)/c₀))
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  exact hE

end
end LSV.PositiveFactor.Scaffold
