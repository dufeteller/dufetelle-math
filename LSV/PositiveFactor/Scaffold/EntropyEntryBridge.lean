/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments
import LSV.Heston.Estimates.EntropyTransfer

/-! actual scalar-score J and joint energy from integrated budgets.
These are intermediate results, not assumptions of a final theorem. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.HestonPreparation

theorem positive_periodic_J_holder_bound {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t ∈ Icc 0 g.T)
    (lo hi D β b : ℝ) (hlo : 0 < lo) (hβb : β.HolderConjugate b)
    (ha : ∀ x, lo ≤ g.a (t,x) ∧ g.a (t,x) ≤ hi)
    (hD : ∀ x, |partialY g.a (t,x)| ≤ D)
    (hK0 : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      0 ≤ S.limitEntropyKField L (t,x))
    (hiK : Integrable (fun x => g.q (t,x)*(S.limitEntropyKField L (t,x))^β)
      (volume.restrict (Icc 0 g.initial.Lx))) :
    S.limitEntropyJSource L t ≤ (3*(D^2+hi^2)/lo)*
      (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^β)^(1/β)*
      ((2:ℝ)^b*(1+∫ x in Icc 0 g.initial.Lx,
        g.q (t,x)*|g.qx (t,x)/g.q (t,x)|^(2*b)))^(1/b) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let q := fun x => g.q (t,x)
  let K := fun x => S.limitEntropyKField L (t,x)
  let σ := fun x => g.qx (t,x)/g.q (t,x)
  let C := 3*(D^2+hi^2)/lo
  have hC : 0 ≤ C := div_nonneg (by positivity) hlo.le
  have hq : Continuous q := g.continuous_q.comp (continuous_const.prodMk continuous_id)
  have hσ : Continuous σ := (g.continuous_qx.comp (continuous_const.prodMk continuous_id)).div
    hq (fun x => (g.positive_q t ht x).ne')
  have hq0 : ∀ᵐ x ∂ν, 0 ≤ q x := ae_of_all _ (fun x => (g.positive_q t ht x).le)
  have hiσ : Integrable (fun x => q x*|σ x|^(2*b)) ν :=
    (hq.mul (hσ.abs.rpow_const (fun _ => Or.inr (mul_nonneg (by norm_num) hβb.symm.pos.le)))).integrableOn_Icc
  have hh := scalar_J_holder_admissible q K σ β b hβb hq.measurable
    (S.limitEntropyKField_slice_measurable hg L t) hσ.measurable hq0 hK0 hq.integrableOn_Icc
    (g.mass_q t ht) hiK hiσ
  have he (x : ℝ) : S.limitEntropyJDensity L (t,x) =
      q x*((partialY g.a (t,x)+g.a (t,x)+g.a (t,x)*σ x)^2/g.a (t,x))*K x := by
    rw [ClassicalSelectedFiniteDensitySequence.limitEntropyJDensity,
      g.limitScalarJMultiplier_book_formula (t,x) ht]
    dsimp [q,K,σ]
    ring
  have hn : ∀ᵐ x ∂ν, 0 ≤ S.limitEntropyJDensity L (t,x) := by
    filter_upwards [hK0,hq0] with x hx hqx
    rw [he]
    exact mul_nonneg (mul_nonneg hqx (div_nonneg (sq_nonneg _) (g.positive_a t x).le)) hx
  have hdom : ∀ᵐ x ∂ν, S.limitEntropyJDensity L (t,x) ≤ C*(q x*(K x*(1+(σ x)^2))) := by
    filter_upwards [hK0,hq0] with x hx hqx
    rw [he]
    have hb := scalar_price_multiplier_quadratic_bound (g.a (t,x)) (partialY g.a (t,x))
      (σ x) lo hi D hlo (ha x).1 (ha x).2 (hD x)
    change _ ≤ C*(1+(σ x)^2) at hb
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hqx) hx]
  have h := integral_mono_of_nonneg hn (hh.1.const_mul C) hdom
  rw [integral_const_mul] at h
  have hbound := h.trans (mul_le_mul_of_nonneg_left hh.2 hC)
  unfold ClassicalSelectedFiniteDensitySequence.limitEntropyJSource
  exact hbound.trans_eq (by simp only [C,q,K,σ,mul_assoc,ν])


/-- Aggregate H, J and Hx in time, then apply the same dissipation
representative's BV entry estimate. Uniform constants are obtained by
bounding rhoStar strictly away from one in the caller. -/
theorem positive_actual_energy_from_components
    {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
    {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)
    (hg : g.SmoothFactorTimeProfile) (δ C Q RH RJ RX : ℝ)
    (hδ : 0 < δ) (hδT : δ < g.T) (hQ : 0 < Q) (hLy : 1 ≤ g.initial.Ly)
    (hlower : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -C ≤ S.limitConditionalEntropy L t)
    (hM : ∀ᵐ t ∂activeTimeMeasure g.T, r.weakInverseFactorMoment t ≤ Q)
    (hH : (∫ t in (δ/2)..g.T, S.limitEntropyHSource L t) ≤ RH)
    (hJ : (∫ t in (δ/2)..g.T, S.limitEntropyJSource L t) ≤ RJ)
    (hX : (∫ t in (δ/2)..g.T, S.limitEntropyHxSource L t) ≤ RX) :
    let R := (2*RH+RJ/2+RX/2)/(1-g.rhoStar)
    (∫ t in δ..g.T, r.timeEnergy t) ≤
      (2*R+max (Real.log 2)
        (-1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(δ-δ/2)))+C)/((1-g.rhoStar)/8) := by
  intro R
  have hsource := actual_integrated_source_budget S hg L (δ/2) RH RJ RX
    (by linarith) (by linarith) hH hJ hX
  exact actual_energy_from_integrated_budgets r hg δ C Q R hδ hδT hQ hLy hlower hM hsource

end
end LSV.PositiveFactor.Scaffold
