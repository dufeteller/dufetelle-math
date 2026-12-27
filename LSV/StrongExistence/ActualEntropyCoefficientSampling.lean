/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.AssociatedCoefficientSampling
import LSV.StrongExistence.ActualEntropyRoots

/-! Compact coefficient sampling and the linear factor-drift source
for the full Fourier entropy inequality. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace LSV.ClassicalPeriodicScalarCurve

variable (g : ClassicalPeriodicScalarCurve)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- The sampled coefficient bounds and convergence on the physical
rectangle, in the coordinates of the signed entropy fields. -/
theorem entropy_sampledField_bounds_tendsto
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n, ∀ᵐ w ∂μ, |g.sampledField (n+1) F w| ≤ B) ∧
      (∀ᵐ w ∂μ, |F w| ≤ B) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => g.sampledField (n+1) F w) atTop (𝓝 (F w)) := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := (measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))).symm e
  obtain ⟨B,hB,hfn,ht⟩ := g.associatedSampledField_bounds_tendsto F hF
  have hb (n : ℕ) : ∀ᵐ w ∂μ, |g.sampledField (n+1) F w| ≤ B := he.quasiMeasurePreserving.ae (hfn n)
  have hc : ∀ᵐ w ∂μ, Tendsto (fun n => g.sampledField (n+1) F w) atTop (𝓝 (F w)) :=
    he.quasiMeasurePreserving.ae ht
  have hl : ∀ᵐ w ∂μ, |F w| ≤ B := by
    have hh := ae_all_iff.mpr hb
    filter_upwards [hh,hc] with w hw hc
    exact le_of_tendsto' hc.abs hw
  exact ⟨B,hB,hb,hl,hc⟩

/-- Correlation on the genuine implicit grid. The factor and correlation
profiles are evaluated at the same right endpoints. -/
theorem entropy_sampled_correlation_bound (n : ℕ) :
    ∀ᵐ w ∂μ, |g.sampledField (n+1) g.timeRho w| ≤ g.rhoStar := by
  filter_upwards [active_rect_ae_cylinder g.T g.initial.Lx g.initial.Ly,
    Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ t ∂activeTimeMeasure g.T, t ∈ Ioc 0 g.T from ae_restrict_mem measurableSet_Ioc)]
    with w _ ht
  change w.1 ∈ Ioc 0 g.T at ht
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
  rw [sampledField,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i w.1 hi]
  exact g.correlation _ (g.time_mem _ (Nat.succ_pos n) i.succ) _

end LSV.ClassicalPeriodicScalarCurve

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- A continuous coefficient sampled at the actual Fourier time nodes
times the density root converges strongly on the same sequence. In
particular this supplies the terms involving (k) and (d) in (15.35). -/
theorem actual_entropy_sampled_density_root_L2 (L : S.StrongDensityLimit)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    let un := fun j w => g.sampledField (L.index j+1) F w*Real.sqrt (S.density (L.index j) w)
    let u := fun w => F w*Real.sqrt (L.density w)
    ∃ (hn : ∀ j, MemLp (un j) 2 μ) (h : MemLp u 2 μ),
      Tendsto (fun j => (hn j).toLp (un j)) atTop (𝓝 (h.toLp u)) := by
  intro un u
  obtain ⟨C,_,hb,hB,ht⟩ := g.entropy_sampledField_bounds_tendsto F hF
  obtain ⟨hn,h,hs⟩ := S.actual_entropy_density_root_L2 L
  have hmeas (j : ℕ) : AEStronglyMeasurable (g.sampledField (L.index j+1) F) μ :=
    (g.sampledField_measurable (L.index j+1) F hF).aestronglyMeasurable
  have ha := ht.mono (fun _ hw => hw.comp L.strict_index.tendsto_atTop)
  exact ⟨_,_,tendsto_L2_mul_bounded_ae (fun j => g.sampledField (L.index j+1) F)
    (fun j w => Real.sqrt (S.density (L.index j) w)) F (fun w => Real.sqrt (L.density w)) hmeas
    hF.aestronglyMeasurable hn h C (fun _ => hb _) hB ha hs⟩

end LSV.ClassicalSelectedFiniteDensitySequence
