/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalForwardLaw
import LSV.StrongExistence.PeriodicLinearSuperposition

/-! Stochastic superposition of the calibrated classical comparator
in Chapter 15, with the original forward equation and conditional moment. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}

section Data

variable (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
  (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
  (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
  (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)

/-- The generator frozen at the comparator's own conditional variance. -/
def comparatorField : PlanarCoefficientField :=
  p.frozenPlanarField (hT := hT)
    (fun i => (p.frozenCoefficient_spatialDerivatives hT hx hy perX perY hd hj i).1)

include hx hy perX perY hd hj

/-- The comparator solves the linear forward equation of this generator,
with the same periodic density at each time. -/
theorem comparatorForwardData
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax) :
    ClassicalPeriodicForwardData (p.comparatorField hT hx hy perX perY hd hj)
      p.density p.temporalDerivative T Lx Ly := by
  let hF (i : Fin 4) := (p.frozenCoefficient_spatialDerivatives hT hx hy perX perY hd hj i).1
  let hper (i : Fin 4) := (p.frozenCoefficient_spatialDerivatives hT hx hy perX perY hd hj i).2
  obtain ⟨hb,ha,hbounds⟩ := p.frozenPlanarField_spatial_bounds (hT := hT) hx hy hF hper
  refine ⟨fun i => (hb i).1,fun i => (ha i).1,fun i => (hb i).2,fun i => (ha i).2,hbounds,
    p.frozenPlanarField_elliptic (hT := hT) hρmax hx hy perX perY hρ hF hper,
    p.continuousSpatialDerivatives hx hy hj,p.periodic,fun t ht z => (p.positive t ht z).le,
    p.mass,p.continuous_temporalDerivative,p.time_derivative,?_⟩
  exact p.frozenPlanarField_adjoint (hT := hT) perX perY hF

end Data

/-- The stochastic integral interface uses the time horizon of a
coefficient record. Only that horizon is used in the certificates. -/
def horizonRecord (T : ℝ) : OriginalLSVCoefficientValues where
  T := T
  a := fun _ => 1
  b := fun _ => 0
  eta := fun _ => 1
  ell := fun _ => 0
  rho := fun _ => 0
  amin := 1
  amax := 1
  etaMax := 1
  rhoStar := 0
  Cd := 0
  amin_pos := zero_lt_one
  amin_le_amax := le_rfl
  etaMax_pos := zero_lt_one
  rhoStar_nonneg := le_rfl
  rhoStar_lt_one := zero_lt_one
  Cd_nonneg := le_rfl
  a_measurable := measurable_const
  b_measurable := measurable_const
  eta_measurable := measurable_const
  ell_measurable := measurable_const
  rho_measurable := measurable_const
  a_bounds := by simp
  eta_bounds := by simp
  rho_bound := by simp
  b_growth := fun _ _ => ⟨0,le_rfl,by simp⟩
  b_one_sided := by simp
  eta_inverse_growth := by
    intro e he
    refine ⟨1,by norm_num,?_⟩
    intro t ht y
    simpa using Real.one_le_exp (show 0 ≤ e*y^2 from by positivity)
  ell_subquadratic := by
    intro e he
    refine ⟨0,le_rfl,?_⟩
    intro t ht x y
    simp only [abs_zero,zero_add]
    positivity

/-- On one canonical path space the frozen comparator has its exact
prescribed torus law at every time and a correlated Brownian equation. -/
theorem exists_comparator_brownian_sde
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax) :
    ∃ P : ProbabilityMeasure (VectorPath T),
      P.map (fun x => x ⟨0,le_rfl,hT.le⟩) = p.cellLaw 0 ⟨le_rfl,hT.le⟩ ∧
      (∀ t : Icc (0 : ℝ) T, P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
        (p.cellLaw t.val t.2).map (rectangularTorusPoint Lx Ly)) ∧
      (horizonRecord T).HasPlanarBrownianPathSDE hT.le
        (p.comparatorField hT hx hy perX perY hd hj) P := by
  letI : Fact (0 < Lx) := ⟨hx⟩
  letI : Fact (0 < Ly) := ⟨hy⟩
  letI : Fact (0 ≤ (horizonRecord T).T) := ⟨hT.le⟩
  let D := p.comparatorForwardData hT hx hy perX perY hd hj hρmax hρ
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : D.cellLaw hT.le t = p.cellLaw t ht := by
    apply Subtype.ext
    change (rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal
      (p.density ((scalarTimeClamp T hT.le t).val,z))) =
      (rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p.density (t,z)))
    rw [scalarTimeClamp_value T hT.le t ht]
  obtain ⟨P,h₀,hP,hS⟩ := ClassicalPeriodicForwardData.exists_periodic_linear_brownian_sde
    (horizonRecord T) hT D hx hy
  exact ⟨P,h₀.trans (he 0 ⟨le_rfl,hT.le⟩),fun t => (hP t).trans
    (congrArg (fun Q => Q.map (rectangularTorusPoint Lx Ly)) (he t.val t.2)),hS⟩

end LSV.ClassicalCalibratedPeriodicSolution
