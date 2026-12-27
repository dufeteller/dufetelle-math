/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StrongDensity
import LSV.Calibration.V5.FluxLimit
import LSV.NarrowStrongDensityIdentification

/-!
# The selected laws and the space-time density coincide at almost every date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


open LSV.Interval (Strong)

theorem borel_limit {σ : ℕ → ℕ} {p : Cylinder → ℝ}
    (h : Strong (D.model P).cylinder (fun n => F.density (σ n)) p) :
    ∃ g : Cylinder → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      Strong (D.model P).cylinder (fun n => F.density (σ n)) g := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ h.2.1 h.1 h.2.2
  let g (z) := |h.1.1.mk p z|
  have hg : p =ᵐ[(D.model P).cylinder] g := by
    filter_upwards [h.1.1.ae_eq_mk,hae] with z hz ht
    have hp : 0 ≤ p z := ge_of_tendsto ht (Eventually.of_forall (fun n => F.nonnegative _ _))
    exact (abs_of_nonneg hp).symm.trans (congrArg abs hz)
  refine ⟨g,h.1.1.stronglyMeasurable_mk.measurable.norm,fun z => abs_nonneg _,
    h.1.congr hg,h.2.1,h.2.2.congr' ?_⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [hg] with z hz
  simp only [hz]

private theorem slice_extended (a : Model) (p : Cylinder → ℝ) (t : ℝ) :
    a.sliceLaw p t = volume.withDensity (fun z => ENNReal.ofReal (a.extended p (t,z))) := by
  rw [Model.sliceLaw,a.plane_eq,← withDensity_indicator a.band_measurable]
  congr 1
  funext z
  by_cases hz : z ∈ a.band <;> simp [Model.extended,hz]

theorem limit_slices {σ : ℕ → ℕ} {p : Cylinder → ℝ} {ν : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : Strong (D.model P).cylinder (fun n => F.density (σ n)) p) (hp : ∀ z, 0 ≤ p z)
    (hn : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))) :
    ∀ᵐ t ∂(D.model P).clock, (ν t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw p t := by
  simp_rw [slice_extended]
  let a := (D.model P)
  refine density_slices_of_narrow_and_spaceTime_L1 a.clock (fun n => F.law (σ n)) ν
    (fun n => a.extended (F.density (σ n))) (a.extended p)
    (fun n => a.extended_integrable (h.2.1 n)) (a.extended_integrable h.1)
    (fun n => ae_of_all _ (a.extended_nonnegative (F.nonnegative _)))
    (ae_of_all _ (a.extended_nonnegative hp)) ?_ (ae_of_all _ hn) ?_
  · intro n
    exact a.ae_clock.mono fun t ht => (F.slice_law _ ht).trans (slice_extended _ _ _)
  exact h.2.2.congr' (Eventually.of_forall fun _ => (a.extended_distance _ _).symm)

/-- Strict extraction, on the full horizon and for a single countable core. -/
structure Limit (F : Sequence D P μ φ) where
  σ : ℕ → ℕ
  strict : StrictMono σ
  ν : ℝ → ProbabilityMeasure (ℝ × ℝ)
  p : Cylinder → ℝ
  continuous : ContinuousOn ν (Icc 0 D.T)
  start : ν 0 = μ
  lives : ∀ t, ∀ᵐ z ∂(ν t : Measure (ℝ × ℝ)), 0 ≤ z.2
  price : ∀ t ∈ Icc 0 D.T, (ν t).map Prod.fst = F.Z.Q t
  narrow : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  density : Strong (D.model P).cylinder (fun n => F.density (σ n)) p
  slices : ∀ᵐ t ∂(D.model P).clock, (ν t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw p t

theorem limit_exists (hφ : V5.Tests.Core φ) : Nonempty F.Limit := by
  obtain ⟨σ,hσ,ν,p,hc,h₀,hl,hQ,hn,hi,hs⟩ := F.compactness hφ
  obtain ⟨g,hg,hp,h⟩ := F.borel_limit (σ := σ) (p := p) ⟨hi,fun _ => F.integrable_density _,hs⟩
  exact ⟨⟨σ,hσ,ν,g,hc,h₀,hl,hQ,hn,hg,hp,h,F.limit_slices h hp hn⟩⟩

end Sequence

end
end LSV.Calibration.CIR
