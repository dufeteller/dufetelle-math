/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyFisher

/-! Removing the regularization after the logarithmic test, using
the same density, Fisher integral and drift fields. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV

/-- Weighted Cauchy–Schwarz for the drift paired with a weak
gradient. The gradient vanishes on the zero set of the density. -/
theorem integrable_energy_drift_gradient {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (p D g : Z → ℝ) (hp : AEMeasurable p μ) (hn : 0 ≤ᵐ[μ] p)
    (hD : AEMeasurable D μ) (hg : AEMeasurable g μ)
    (iD : Integrable (fun z => D z^2*p z) μ) (ig : Integrable (fun z => g z^2/p z) μ)
    (hzero : ∀ᵐ z ∂μ, p z=0 → g z=0) :
    Integrable (fun z => D z*g z) μ := by
  let r := fun z => Real.sqrt (p z)
  have hr : AEMeasurable r μ := Real.continuous_sqrt.measurable.comp_aemeasurable hp
  have i₁ : MemLp (fun z => D z*r z) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hD.mul hr).aestronglyMeasurable).2 (iD.congr ?_)
    filter_upwards [hn] with z h
    change D z^2*p z=(D z*Real.sqrt (p z))^2
    rw [mul_pow,Real.sq_sqrt h]
  have i₂ : MemLp (fun z => g z/r z) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hg.div hr).aestronglyMeasurable).2 (ig.congr ?_)
    filter_upwards [hn] with z h
    change g z^2/p z=(g z/Real.sqrt (p z))^2
    rw [div_pow,Real.sq_sqrt h]
  apply (i₁.integrable_mul i₂).congr
  filter_upwards [hn,hzero] with z hz h
  change (D z*Real.sqrt (p z))*(g z/Real.sqrt (p z))=D z*g z
  rcases hz.eq_or_lt with hz | hz
  · simp [h hz.symm]
  · field_simp [(Real.sqrt_pos.mpr hz).ne']

/-- Coercivity and the weighted drift bound deduce both the Fisher
integral and the unregularized entropy identity from the logarithmic
test. All quotients use the zero convention at zero density. -/
theorem energyEntropy_unregularized_of_balance
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} [IsFiniteMeasure ν] {μ : Measure Z}
    (p₀ pₜ : X → ℝ) (p Q gx gy dx dy : Z → ℝ) {κ B : ℝ} (hκ : 0 < κ)
    (i₀ : MemLp p₀ 2 ν) (iₜ : MemLp pₜ 2 ν) (n₀ : 0 ≤ᵐ[ν] p₀) (nₜ : 0 ≤ᵐ[ν] pₜ)
    (hmass : (∫ x, pₜ x ∂ν)=∫ x, p₀ x ∂ν)
    (mp : AEMeasurable p μ) (np : 0 ≤ᵐ[μ] p)
    (hx : MemLp gx 2 μ) (hy : MemLp gy 2 μ) (iQ : Integrable Q μ)
    (mdx : AEMeasurable dx μ) (mdy : AEMeasurable dy μ)
    (iDx : Integrable (fun z => dx z^2*p z) μ) (iDy : Integrable (fun z => dy z^2*p z) μ)
    (hQ : ∀ᵐ z ∂μ, κ*(gx z^2+gy z^2)≤Q z ∧ Q z≤B*(gx z^2+gy z^2))
    (hzero : ∀ᵐ z ∂μ, p z=0 → gx z=0 ∧ gy z=0)
    (hw : ∀ ε : ℝ, 0<ε →
      (∫ x, energyEntropyBeta ε (pₜ x) ∂ν)-(∫ x, energyEntropyBeta ε (p₀ x) ∂ν) =
        -(∫ z, Q z/(p z+ε)+p z/(p z+ε)*(dx z*gx z+dy z*gy z) ∂μ)) :
    Integrable (fun z => (gx z^2+gy z^2)/p z) μ ∧
    Integrable (fun z => Q z/p z) μ ∧
    Integrable (fun z => dx z*gx z) μ ∧ Integrable (fun z => dy z*gy z) μ ∧
    (∫ x, pₜ x*Real.log (pₜ x) ∂ν)-(∫ x, p₀ x*Real.log (p₀ x) ∂ν) =
      -(∫ z, Q z/p z+dx z*gx z+dy z*gy z ∂μ) := by
  have iD : Integrable (fun z => (dx z^2+dy z^2)*p z) μ := by
    simp_rw [add_mul]
    exact iDx.add iDy
  have iF := energyEntropy_fisher_of_regularized_balance p₀ pₜ p Q gx gy dx dy hκ
    i₀ iₜ n₀ nₜ mp np hx hy iQ mdx mdy iD (hQ.mono (fun _ hw => hw.1)) (fun ε hε _ => hw ε hε)
  have iFx : Integrable (fun z => gx z^2/p z) μ := by
    refine iF.mono' (hx.aemeasurable.pow_const 2 |>.div mp).aestronglyMeasurable ?_
    filter_upwards [np] with z hz
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hz)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hz
  have iFy : Integrable (fun z => gy z^2/p z) μ := by
    refine iF.mono' (hy.aemeasurable.pow_const 2 |>.div mp).aestronglyMeasurable ?_
    filter_upwards [np] with z hz
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hz)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hz
  have iQ' : Integrable (fun z => Q z/p z) μ := by
    refine (iF.const_mul B).mono' (iQ.aemeasurable.div mp).aestronglyMeasurable ?_
    filter_upwards [np,hQ] with z hz hq
    have hpos : 0 ≤ Q z :=
      (mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hq.1
    rw [Real.norm_of_nonneg (div_nonneg hpos hz)]
    exact (div_le_div_of_nonneg_right hq.2 hz).trans_eq (mul_div_assoc _ _ _)
  have iGx := integrable_energy_drift_gradient p dx gx mp np mdx hx.aemeasurable iDx iFx
    (hzero.mono (fun _ hw hz => (hw hz).1))
  have iGy := integrable_energy_drift_gradient p dy gy mp np mdy hy.aemeasurable iDy iFy
    (hzero.mono (fun _ hw hz => (hw hz).2))
  have hz : ∀ᵐ z ∂μ, p z=0 → Q z=0 ∧ dx z*gx z+dy z*gy z=0 := by
    filter_upwards [hQ,hzero] with z hq hz h
    obtain ⟨e₁,e₂⟩ := hz h
    simp only [e₁,e₂,zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at hq ⊢
    exact ⟨le_antisymm hq.2 hq.1, trivial⟩
  refine ⟨iF,iQ',iGx,iGy,?_⟩
  have result := energyEntropy_balance_limit p₀ pₜ p Q (fun z => dx z*gx z+dy z*gy z)
    i₀ iₜ n₀ nₜ hmass mp np iQ' (iGx.add iGy) hz hw
  simpa only [add_assoc] using result

end LSV
