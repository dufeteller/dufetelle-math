/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCurrentJets

/-! The canonical periodic representative of the classical time
derivative is the original divergence equation. -/

open Set
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The forward equation supplies a time derivative on every spatial
period and on the time boundary, with the original density. -/
def withPeriodicTemporalDerivative (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    ClassicalCalibratedPeriodicSolution d T Lx Ly where
  density := p.density
  temporalDerivative w := (d w.1).classicalForward (fun z => p.density (w.1,z)) w.2
  continuous_density := p.continuous_density
  continuous_temporalDerivative :=
    (p.continuousOn_classical_price_current hT hx hy perX perY hd hj).2.add
      (p.continuousOn_classical_factor_current hT hd hj).2
  time_derivative t ht z hz := by
    rw [← p.forward t ht z hz]
    exact p.time_derivative t ht z hz
  spatial_regular := p.spatial_regular
  periodic := p.periodic
  positive := p.positive
  mass := p.mass
  forward _ _ _ _ := rfl

/-- The selected temporal derivative has continuous periodic spatial
sections. These are the sections used by the logarithmic weak test. -/
theorem periodicTemporalDerivative_regular (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    let P := p.withPeriodicTemporalDerivative hT hx hy perX perY hd hj
    ∀ t ∈ Icc 0 T, Continuous (fun z => P.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => P.temporalDerivative (t,z)) Lx Ly := by
  intro P t ht
  let D := d t
  let u := fun z => p.density (t,z)
  have hp : PeriodicXY u D.Lx D.Ly := by
    change PeriodicXY _ (d t).Lx (d t).Ly
    rw [perX t ht,perY t ht]
    exact p.periodic t ht
  have hc := D.classicalCurrents_regular u (p.spatial_regular t ht) (p.positive t ht) hp
  have cx := hc.2.2.2.2.1
  have px := hc.2.2.2.2.2.1
  have cy := hc.2.2.2.2.2.2.1
  have py := hc.2.2.2.2.2.2.2
  change Continuous (fun z => D.classicalForward u z) ∧ PeriodicXY (fun z => D.classicalForward u z) Lx Ly
  unfold PeriodicLSVCoefficients.classicalForward
  constructor
  · exact (continuous_partialX_of_contDiff_one _ cx).add (continuous_partialY_of_contDiff_one _ cy)
  · rw [← perX t ht,← perY t ht]
    exact (periodicXY_partialX_of_contDiff_one _ _ _ cx px).add
      (periodicXY_partialY_of_contDiff_one _ _ _ cy py)

end LSV.ClassicalCalibratedPeriodicSolution
