/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Confinement
import LSV.NarrowStrongDensityIdentification

/-!
# The selected density and the continuous limit curve represent the same laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


private theorem slice_extended (a : Model) (p : Cylinder → ℝ) (t : ℝ) :
    a.sliceLaw p t = volume.withDensity (fun z => ENNReal.ofReal (a.extended p (t,z))) := by
  rw [Model.sliceLaw,a.plane_eq,← withDensity_indicator a.band_measurable]
  congr 1
  funext z
  by_cases hz : z ∈ a.band <;> simp [Model.extended,hz]

theorem limit_slices {σ : ℕ → ℕ} {p : Cylinder → ℝ} {ν : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : DensityLimit P (fun n => F.density (σ n)) p) (hp : ∀ z, 0 ≤ p z)
    (hn : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))) :
    ∀ᵐ t ∂d.scalarModel.clock, (ν t : Measure (ℝ × ℝ)) = d.scalarModel.sliceLaw p t := by
  simp_rw [slice_extended]
  let a := d.scalarModel
  refine density_slices_of_narrow_and_spaceTime_L1 a.clock (fun n => F.law (σ n)) ν
    (fun n => a.extended (F.density (σ n))) (a.extended p)
    (fun n => a.extended_integrable (h.strong.2.1 n)) (a.extended_integrable h.strong.1)
    (fun n => ae_of_all _ (a.extended_nonnegative (F.nonnegative _)))
    (ae_of_all _ (a.extended_nonnegative hp)) ?_ (ae_of_all _ hn) ?_
  · intro n
    exact a.ae_clock.mono fun t ht => (F.slice_law _ ht).trans (slice_extended _ _ _)
  exact h.strong.2.2.congr' (Eventually.of_forall fun _ => (a.extended_distance _ _).symm)

/-- Strict extraction, on the full horizon and for a single countable core. -/
structure Limit (F : Sequence H Y φ) where
  σ : ℕ → ℕ
  strict : StrictMono σ
  ν : ℝ → ProbabilityMeasure (ℝ × ℝ)
  p : Cylinder → ℝ
  continuous : ContinuousOn ν (Icc 0 d.T)
  start : ν 0 = μ
  lives : ∀ t, d.Lives (ν t)
  price : ∀ t ∈ Icc 0 d.T, (ν t).map Prod.fst = Z.Q t
  narrow : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  density : DensityLimit P (fun n => F.density (σ n)) p
  slices : ∀ᵐ t ∂d.scalarModel.clock, (ν t : Measure (ℝ × ℝ)) = d.scalarModel.sliceLaw p t

theorem limit_exists (hφ : Tests.Core φ) : Nonempty F.Limit := by
  obtain ⟨σ,hσ,ν,p,hc,h₀,hl,hQ,hn,hi,hs⟩ := F.compactness hφ
  obtain ⟨g,hg,hp,h⟩ := F.borel_limit (F.density_limit σ p hi hs)
  exact ⟨⟨σ,hσ,ν,g,hc,h₀,hl,hQ,hn,hg,hp,h,F.limit_slices h hp hn⟩⟩

end Sequence
end
end LSV.Calibration.V5
