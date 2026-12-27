/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Superposition
import LSV.Interval.PathSDE
import LSV.Interval.PathPrice
import LSV.Interval.PathConditioning

/-!
# Calibrated weak existence on an arbitrary open factor interval

The input consists of the Borel data, the scalar ellipticity and
regularity assumptions, the time-dependent Lyapunov bound, the
directional derivative and power estimates and the initial law.

One witness supplies the canonical probability, the scalar target,
both Brownian motions, the stochastic integrals and a single Borel
density. The conclusions concern this choice, without uniqueness of
the two-dimensional law. No autonomy assumption is made.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

open Clock

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}

variable {A : Target d} {D : Directions d} {B : Bounds P D}

/-- The entire conclusion on one probability space. The denominator
in the conditional expectation is definitionally the denominator in
the stochastic equation. The exponents come after the density. -/
structure CalibratedSolution (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) where
  target : ScalarRealization A μ
  law : ProbabilityMeasure (Paths d.T)
  p : Cylinder → ℝ
  borel : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  initial : (law : Measure (Paths d.T)).map (fun z => z (origin d)) = (μ : Measure (ℝ × ℝ))
  sde : WeakSDE d p law
  nonexit : ∀ᵐ z ∂(law : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I
  coefficients : IntegratedCoefficients d p law
  denominator : Measurable (d.denominator p) ∧ ∀ tx, 0 < d.denominator p tx
  exact : ExactMoment d p law
  calibration : ∀ t : Icc (0:ℝ) d.T,
    (law : Measure (Paths d.T)).map (fun z => (z t).1) = (target.Q t.val : Measure ℝ)
  price : Martingale (fun t (z : Paths d.T) => exp (z t).1) (natural d law) (law : Measure _)
  occupation : (d.clock.prod (law : Measure (Paths d.T))).map (InteriorEquation.PathLaw.sample d) =
    d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended p w))
  slices : ∀ᵐ t ∂d.clock, ∀ ht : t ∈ Icc 0 d.T,
    (law : Measure (Paths d.T)).map (fun z => z ⟨t,ht⟩) =
      volume.withDensity (fun z => ENNReal.ofReal (d.extended p (t,z)))
  regularity : ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, B.Allows r → Sobolev d (d.extended p) δ r

/-- Weak existence and exact calibration for a general open interval. -/
theorem calibrated_weak_existence (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) := by
  obtain ⟨Z,p,C,h,he,hi,ho,hs,hr,_⟩ := calibrated_planar_existence A B μ hμ
  obtain ⟨L,H,hn⟩ := h.superposition A he hμ
  obtain ⟨S⟩ := H.sde A hμ
  refine ⟨⟨Z,L,p,h.measurable,h.nonnegative,?_,S,hn,H.coefficients,h.denominator,H.exact_moment,
    H.projected,H.true_price hμ,H.occupation.trans ho,?_,hr⟩⟩
  · rw [H.marginal]
    exact congrArg (fun ν : ProbabilityMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ))) h.initial
  filter_upwards [hs] with r h'
  intro ht
  exact (H.marginal ⟨r,ht⟩).trans h'

namespace CalibratedSolution
variable (S : CalibratedSolution A B μ)

/-- The positive continuous scalar density belongs to the target
chosen in the same witness, at every strictly positive time. -/
def priceDensity (S : CalibratedSolution A B μ) : PriceDensity d.T S.target.Q :=
  S.target.density

theorem density_measurable : Measurable (d.extended S.p) :=
  d.extended_measurable S.borel

theorem density_nonnegative (w : Point) : 0 ≤ d.extended S.p w :=
  d.extended_nonnegative S.nonnegative w

theorem density_zero {w : Point} (hw : w.2.2 ∉ d.I) : d.extended S.p w = 0 :=
  indicator_of_notMem (show w.2 ∉ d.band from fun he => hw he.2) _

/-- Integrability of the density itself holds up to time zero. -/
theorem density_integrable : Integrable (d.extended S.p) d.ambient := by
  have h : Integrable (fun _ : Point => (1 : ℝ))
      ((d.clock.prod (S.law : Measure (Paths d.T))).map (InteriorEquation.PathLaw.sample d)) :=
    integrable_const _
  rw [S.occupation,integrable_withDensity_iff_integrable_smul₀'
    S.density_measurable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (S.density_nonnegative _)] using h

/-- In particular, both raw spatial derivatives are integrable
on every positive-time slab, even for an unbounded interval. -/
theorem raw_derivatives {δ : ℝ} (hδ : 0 < δ) (v : ℝ × ℝ)
    (hv : v = (1,0) ∨ v = (0,1)) :
    ∃ G : Point → ℝ, Integrable G (d.slab δ) ∧
      ∀ᵐ t ∂d.late δ, Integrable (fun z => d.extended S.p (t,z)) volume ∧
        HasWeakDirectionalDerivative (fun z => d.extended S.p (t,z)) (fun z => G (t,z)) v := by
  obtain ⟨r,hr⟩ := B.some_exponent
  have hh := S.regularity δ hδ r hr
  have hd : DirectionalRegularity (d.late δ) (d.extended S.p) r v := by
    rcases hv with rfl|rfl
    · exact hh.price
    exact hh.factor
  obtain ⟨_,G,_,_,_,_,hi,_,hg⟩ := hd
  exact ⟨G,hi,hg.mono fun _ h => ⟨h.2.1,h.2.2.2⟩⟩

end CalibratedSolution
end
end LSV.Interval
