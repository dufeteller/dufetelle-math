/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositivePeriodicDiagonal

/-! A single positive-profile subsequence with the exact selected limit,
a price lower bound and both primitive budgets of Lemma 15.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The inner approximations retain the strict lower marginal bound,
the timewise inverse budget and the strip dissipation on the very
diagonal along which the actual conditional moments converge. -/
theorem PositiveFactorWeakSolution.exists_periodic_conditional_moment_diagonal
    (S : PositiveFactorWeakSolution A P F μ I) (β δ R : ℝ)
    (hβ : 1 < β) (hβν : β*P.gamma < P.nu) (hδ : 0 < δ) (hδT : δ < A.T) (hR : 0 ≤ R) :
    let G := F.selected μ I F.sourceDerivatives
    let d := F.coefficients
    let j := S.common.index
    let k := fun n i => (G n).curve.subsequence i
    let E := fun n => (d n).periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    let p := fun n i => (d n).periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (k n i)
    let V := fun n i => originalVarianceApproximation A.T (k n i) (d n).ell
    ∃ (s r : ℕ → ℕ) (c B H : ℝ), StrictMono r ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ H ∧
      (∀ i, let n := j (r i); let l := s (r i)
        R+1 ≤ (k n l : ℝ) ∧
        (∫ t in δ..A.T, ((E n).dissipation (k n l)).timeEnergy t) ≤ H ∧
        (∀ᵐ t ∂compactTimeMeasure A.T,
          Integrable (fun z => (V n l (t,z))^(-β)*p n l (t,z)) volume ∧
            (∫ z, (V n l (t,z))^(-β)*p n l (t,z)) ≤ B) ∧
        (∀ᵐ t ∂volume.restrict (Ioc δ A.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
          c ≤ wholeSpaceFactorIntegral (p n l) (t,x))) ∧
      (∀ᵐ tx ∂((compactTimeMeasure A.T).prod (volume : Measure ℝ)),
        Tendsto (fun i =>
          let n := j (r i); let l := s (r i)
          wholeSpaceFactorIntegral (fun w => V n l w*p n l w) tx /
            wholeSpaceFactorIntegral (p n l) tx) atTop
          (𝓝 (positiveModelMoment (F.coefficients 0) S.common.density tx))) := by
  intro G d j k E p V
  obtain ⟨H₀,hH₀,hPrim⟩ := F.primitive_source_budget μ I
  obtain ⟨_,_,H,_,_,hH,hEnergy⟩ := F.periodic_energy_tail μ I F.sourceDerivatives
    H₀ hH₀ hPrim F.sourceDerivatives_price_zero δ hδ hδT
  obtain ⟨B,hB,hInv⟩ := F.periodic_inverse_variance_power_tail μ I F.sourceDerivatives
    β (by linarith) hβν
  obtain ⟨c,hc,hLow⟩ := F.periodic_price_marginal_uniform_tail μ I δ R hδ hR
  let W := fun n l =>
    R+1 ≤ (k n l : ℝ) ∧
    (∫ t in δ..A.T, ((E n).dissipation (k n l)).timeEnergy t) ≤ H ∧
      (∀ᵐ t ∂compactTimeMeasure A.T,
        Integrable (fun z => (V n l (t,z))^(-β)*p n l (t,z)) volume ∧
          (∫ z, (V n l (t,z))^(-β)*p n l (t,z)) ≤ B) ∧
      (∀ᵐ t ∂volume.restrict (Ioc δ A.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        c ≤ wholeSpaceFactorIntegral (p n l) (t,x))
  have hlarge : ∀ᶠ k : ℕ in atTop, R+1 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hW (n : ℕ) : ∀ᶠ l in atTop, W n l := by
    obtain ⟨l₁,hl₁⟩ := hEnergy n
    obtain ⟨l₂,hl₂⟩ := hInv n
    have hl := (G n).curve.strictMono.tendsto_atTop.eventually hLow
    have hlarge' := (G n).curve.strictMono.tendsto_atTop.eventually hlarge
    filter_upwards [eventually_ge_atTop l₁,eventually_ge_atTop l₂,hl,hlarge'] with l h₁ h₂ h₃ h₄
    exact ⟨h₄,(hl₁ l h₁).1,hl₂ l h₂,h₃ n⟩
  obtain ⟨s,hs,hp,hV⟩ := F.exists_periodic_diagonal_of_tails μ I S.common W hW
  let pₙ := fun i => p (j i) (s i)
  let vₙ := fun i w => V (j i) (s i) w*pₙ i w
  let p₀ := S.common.density
  let v₀ := fun w => Real.exp (F.logV w)*p₀ w
  let pn := fun i => wholeSpaceFactorIntegral (pₙ i)
  let vn := fun i => wholeSpaceFactorIntegral (vₙ i)
  let p0 := wholeSpaceFactorIntegral p₀
  let v0 := wholeSpaceFactorIntegral v₀
  let κ := compactTimeMeasure A.T
  let m := κ.prod (volume : Measure ℝ)
  have hp0 := wholeSpaceFactorIntegral_integrable A.T p₀ hp.integrable
  have hv0 := wholeSpaceFactorIntegral_integrable A.T v₀ hV.integrable
  have hpn := fun n => wholeSpaceFactorIntegral_integrable A.T (pₙ n) (hp.approximants_integrable n)
  have hvn := fun n => wholeSpaceFactorIntegral_integrable A.T (vₙ n) (hV.approximants_integrable n)
  have hpL : Tendsto (fun n => ∫ tx, |pn n tx-p0 tx| ∂m) atTop (𝓝 0) :=
    factor_marginal_L1_tendsto _ _ _ _ _ hp.approximants_integrable hp.integrable hp.tendsto
  have hvL : Tendsto (fun n => ∫ tx, |vn n tx-v0 tx| ∂m) atTop (𝓝 0) :=
    factor_marginal_L1_tendsto _ _ _ _ _ hV.approximants_integrable hV.integrable hV.tendsto
  obtain ⟨r₁,hr₁,hpAE⟩ := exists_subsequence_ae_of_L1 pn p0 hpn hp0 hpL
  obtain ⟨r₂,hr₂,hvAE⟩ := exists_subsequence_ae_of_L1 (fun n => vn (r₁ n)) v0
    (fun n => hvn (r₁ n)) hv0 (hvL.comp hr₁.tendsto_atTop)
  let shift : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have hshift := measurePreserving_prodAssoc κ (volume : Measure ℝ) (volume : Measure ℝ)
  have hI := (Calibration.completedConditionalMoment_ae_identification
    (p₀ ∘ shift) ((fun w => Real.exp (F.logV w)) ∘ shift)
    (S.common.measurable.comp shift.measurable) ((d 0).ell_measurable.exp.comp shift.measurable)
    (hshift.integrable_comp_of_integrable hp.integrable)
    (ae_of_all _ (fun w => S.common.nonnegative (shift w)))
    (ae_of_all _ (fun w _ => Real.exp_pos _))
    (hshift.integrable_comp_of_integrable hV.integrable)).1
  refine ⟨s,r₁ ∘ r₂,c,B,H,hr₁.comp hr₂,hc,hB,hH,fun i => (hs ((r₁ ∘ r₂) i)).2,?_⟩
  filter_upwards [hpAE,hvAE,S.log_density_price_marginal_positive,hI] with tx ha hv hpos hi
  have hM : positiveModelMoment (F.coefficients 0) p₀ tx = v0 tx/p0 tx := hi hpos.ne'
  rw [hM]
  exact hv.div (ha.comp hr₂.tendsto_atTop) hpos.ne'

end LSV.PositiveFactor
