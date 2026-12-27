/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments
import LSV.Heston.Estimates.EntropyCoercivity
import LSV.Classical.ActualUniformEntropyFromBudgets

/-! The BV entry estimate for the actual Heston periodic approximations. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues

/-- Uniform dissipation and terminal entropy bounds on the selected periodic
family. The entropy representative and the time energy refer to the same
density and weak derivative fields. -/
theorem periodic_energy_budget
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ C U B : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let S := F.systems k
        let L := F.limit k
        let r := F.dissipation k
        (∫ t in δ..A.T, r.timeEnergy t) ≤ B ∧
        ∃ (H : ℝ → ℝ) (H_T : ℝ),
          S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 A.T)] H ∧
          LocallyBoundedVariationOn H (Ioo 0 A.T) ∧
          (∀ t ∈ Ioo 0 A.T, ContinuousWithinAt H (Ici t) t) ∧
          Tendsto H (𝓝[<] A.T) (𝓝 H_T) ∧
          (∀ t ∈ Ico δ A.T, -C ≤ H t ∧ H t ≤ U) ∧
          -C ≤ H_T ∧ H_T ≤ U := by
  intro G
  obtain ⟨C,Q,R,hC,hQ,hR,hbudgets⟩ :=
    periodic_entropy_coercivity A P μ hpos hprice hpositive hinverse δ hδ hδT
  let c₀ := (1-|P.rho|)/8
  let Θ := max (Real.log 2) (-1/2*Real.log (2*(c₀/(4*Q))*(δ-δ/2)))
  let U := 2*R+Θ
  let B := max 0 ((U+C)/c₀)
  have hc : 0 < c₀ := div_pos (sub_pos.mpr P.rho_bound) (by norm_num)
  have hΘ : 0 ≤ Θ := (Real.log_nonneg (by norm_num)).trans (le_max_left _ _)
  have hU : 0 ≤ U := by dsimp [U]; linarith
  refine ⟨C,U,B,hC,hU,le_max_left _ _,?_⟩
  intro n c d F
  obtain ⟨j₀,hj⟩ := hbudgets n
  refine ⟨j₀,?_⟩
  intro j hj₀ k S L r
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  obtain ⟨hl,hm,hs⟩ := hj j hj₀
  obtain ⟨H,H_T,he,hBV,hr,ht,hb,hTL,hTU,hE⟩ :=
    r.actual_uniform_entropy_energy_of_budgets hg δ C Q R hδ hδT hQ hl hm hs
  refine ⟨?_,H,H_T,he,hBV,hr,ht,hb,hTL,hTU⟩
  apply le_trans _ (le_max_right 0 ((U+C)/c₀))
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  exact hE

end
end LSV.Heston
