/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments
import LSV.Classical.WeakEntropyCoercivity

/-! The inverse CIR moment supplies coercivity for the selected dissipation. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues

/-- Apply the existing threshold inequality to the same periodic density
and the actual dissipation that was selected before choosing the cutoff. -/
theorem periodic_entropy_coercivity
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ C Q R : ℝ, 0 ≤ C ∧ 0 < Q ∧ 0 ≤ R ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let S := F.systems k
        let L := F.limit k
        let r := F.dissipation k
        (∀ᵐ t ∂volume.restrict (Ioo 0 A.T), -C ≤ S.limitConditionalEntropy L t) ∧
        (∀ᵐ t ∂volume.restrict (Icc (δ/2) δ),
          Real.log 2 ≤ S.limitConditionalEntropy L t →
            Real.exp (2*S.limitConditionalEntropy L t) ≤ 4*Q*r.timeEnergy t) ∧
        (∫ t in (δ/2)..A.T, |S.limitEntropySource L t|) ≤ R := by
  intro G
  obtain ⟨C,Q,R,hC,hQ,hR,hbudgets⟩ :=
    periodic_moment_and_source_budgets A P μ hpos hprice hpositive hinverse δ hδ hδT
  refine ⟨C,Q,R,hC,hQ,hR,?_⟩
  intro n c d F
  obtain ⟨j₀,hj⟩ := hbudgets n
  refine ⟨j₀,?_⟩
  intro j hj₀ k S L r
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hLy : 1 ≤ g.initial.Ly := by
    change 1 ≤ 2*driftTorusRadius k
    unfold driftTorusRadius
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hl,hm,hs⟩ := hj j hj₀
  refine ⟨ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hl,?_,hs⟩
  have hhalf : 0 < δ/2 := by positivity
  have hsub : Icc (δ/2) δ ⊆ Ioc 0 A.T :=
    fun t ht => ⟨hhalf.trans_le ht.1,ht.2.trans hδT.le⟩
  have hco := r.actual_weak_entropy_threshold_coercivity hg hLy
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm,
    ae_restrict_of_ae_restrict_of_subset hsub hco] with t hmt ht
  exact ht Q hmt

end
end LSV.Heston
