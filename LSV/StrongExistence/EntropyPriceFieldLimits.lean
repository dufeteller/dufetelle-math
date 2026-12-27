/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropyCoefficientSampling
import LSV.Classical.ActualEntropyHxDensityLimit

/-! Conditional price-time fields needed as multipliers of the strongly
convergent density roots. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace LSV

/-- An almost-everywhere bound uniform over a sequence survives a limit
in measure. -/
theorem tendstoInMeasure_abs_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (F : X → ℝ) (C : ℝ)
    (hf : TendstoInMeasure μ f atTop F) (hb : ∀ n, ∀ᵐ w ∂μ, |f n w| ≤ C) :
    ∀ᵐ w ∂μ, |F w| ≤ C := by
  obtain ⟨s,_,hs⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.mpr (fun n => hb (s n))] with w hw hb
  exact le_of_tendsto' hw.abs hb

/-- A continuous real map preserves convergence in measure on a finite
measure space. -/
theorem tendstoInMeasure_continuous_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : ℕ → X → ℝ) (F : X → ℝ) (h : ℝ → ℝ) (hh : Continuous h)
    (hf : TendstoInMeasure μ f atTop F) (hm : ∀ n, AEStronglyMeasurable (f n) μ) :
    TendstoInMeasure μ (fun n => h ∘ f n) atTop (h ∘ F) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => hh.comp_aestronglyMeasurable (hm n))).mpr
  intro s hs
  obtain ⟨r,hr,ht⟩ := (hf.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨r,hr,ht.mono (fun w hw => (hh.tendsto (F w)).comp hw)⟩

namespace ClassicalPeriodicScalarCurve

/-- Projection from the active rectangle to its actual time-price
cylinder preserves null sets. -/
theorem entropy_price_projection_qmp (g : ClassicalPeriodicScalarCurve) :
    Measure.QuasiMeasurePreserving (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1))
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) (activePriceMeasure g.T g.initial.Lx) := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  exact Measure.quasiMeasurePreserving_fst.comp (he.symm e).quasiMeasurePreserving

/-- Lift a convergent sequence of actual price-time multiplier fields to
the active rectangle, preserving the same selected limit. -/
theorem entropy_price_lift_tendstoInMeasure (g : ClassicalPeriodicScalarCurve)
    (f : ℕ → ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (hf : TendstoInMeasure (activePriceMeasure g.T g.initial.Lx) f atTop F)
    (hm : ∀ n, AEStronglyMeasurable (f n) (activePriceMeasure g.T g.initial.Lx)) :
    TendstoInMeasure (activeRectMeasure g.T g.initial.Lx g.initial.Ly)
      (fun n (w : ℝ × (ℝ × ℝ)) => f n (w.1,w.2.1)) atTop (fun w => F (w.1,w.2.1)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hm n).comp_quasiMeasurePreserving g.entropy_price_projection_qmp)).mpr
  intro s hs
  obtain ⟨r,hr,ht⟩ := (hf.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨r,hr,g.entropy_price_projection_qmp.ae ht⟩

end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly
local notation "μx" => activePriceMeasure g.T g.initial.Lx

/-- The selected conditional variance moment converges in measure and has
uniform bounds from primitive compact coefficients. -/
theorem actual_entropy_variance_moment_multipliers (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    let m := fun j tx => S.sourceMoment (L.index j) g.timeV tx
    let M := g.limitConditionalMoment L.density
    (∀ j, AEStronglyMeasurable (m j) μx) ∧ AEStronglyMeasurable M μx ∧
      TendstoInMeasure μx m atTop M ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ j, ∀ᵐ tx ∂μx, |m j tx| ≤ C) ∧ ∀ᵐ tx ∂μx, |M tx| ≤ C := by
  intro m M
  have hn (j : ℕ) : Integrable (m j) μx :=
    S.sourceMoment_integrable g.timeV hg.V.continuous (L.index j)
  have he := (S.actual_source_moments_L1 hg L).1
  have hi : Integrable M μx := he.1
  have hc := tendstoInMeasure_of_integral_abs_sub_tendsto_zero m M hn hi he.2
  obtain ⟨C,hC,hb⟩ := S.sourceMoment_uniform_bound g.timeV hg.V.continuous
  refine ⟨fun _ => (hn _).aestronglyMeasurable,hi.aestronglyMeasurable,hc,C,hC,fun _ => hb _,?_⟩
  exact tendstoInMeasure_abs_bound m M C hc (fun _ => hb _)

/-- The variance tilt used to center the full entropy source has its
actual covariance mean in the same limit. -/
theorem actual_entropy_covariance_mean_multipliers (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    let m := fun j => S.covarianceMeanField (L.index j)
    let M := S.limitCovarianceMeanField L
    (∀ j, AEStronglyMeasurable (m j) μx) ∧ AEStronglyMeasurable M μx ∧
      TendstoInMeasure μx m atTop M ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ j, ∀ᵐ tx ∂μx, |m j tx| ≤ C) ∧ ∀ᵐ tx ∂μx, |M tx| ≤ C := by
  intro m M
  have hn (j : ℕ) : Integrable (m j) μx := S.covarianceMeanField_integrable hg (L.index j)
  have he := S.actual_covariance_mean_L1 hg L
  have hc := tendstoInMeasure_of_integral_abs_sub_tendsto_zero m M hn he.1 he.2
  obtain ⟨C,hC,hb⟩ := S.covarianceMeanField_uniform_bound hg
  refine ⟨fun _ => (hn _).aestronglyMeasurable,he.1.aestronglyMeasurable,hc,C,hC,fun _ => hb _,?_⟩
  exact tendstoInMeasure_abs_bound m M C hc (fun _ => hb _)

end ClassicalSelectedFiniteDensitySequence
end LSV
