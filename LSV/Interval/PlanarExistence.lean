/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SobolevExistence
import LSV.Interval.BoundaryConvergence

/-!
# Calibrated Fokker--Planck existence on the entire plane

The logarithmic balance is proved from the interior equation. It is
not an extra hypothesis. Both spatial derivatives and every planar
test refer to one and the same curve.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

variable {D : Directions d} {pn : ℕ → Cylinder → ℝ}

theorem InteriorEquation.planar_balance (h : InteriorEquation P μ Q p C)
    (hl : DensityLimit P pn p) (A : Target d) (B : Bounds P D) (hμ : P.Initial μ)
    (f : smoothCompactTests) :
    Balance d μ C (d.occupation p) (fun w => f w.2) (d.planar p f) := by
  have := hl.finite_occupation
  choose J hv hr using P.edge_profile p f
  have hh : ∀ᵐ w ∂d.occupation p, ∀ n, (J n).rate p f w = P.edgeRate p f n w :=
    (d.occupation_domain p).mono fun _ hw n => hr n _ hw
  exact Balance.limit (fun n => (J n).test p f h)
    (cutoff_endpoint P hμ.1 ⟨le_rfl,d.T_pos.le⟩ hv f)
    (fun t ht => cutoff_endpoint P (h.lives t ht) ht hv f)
    ((h.edge_limit hl A B hμ f).replace hh)

theorem Model.planar_measurable (d : Model) (hp : Measurable p) (f : smoothCompactTests) :
    Measurable (d.planar p f) := by
  have hm (g : smoothCompactTests) : Measurable (fun w : Point => g w.2) :=
    g.property.1.continuous.measurable.comp measurable_snd
  have hv := (d.measurable_effective hp).comp measurable_cylinderPoint
  have he := (d.meta'.pow_const (2 : ℕ)).div_const (2:ℝ)
  exact (((d.mb.mul (hm (testDy f))).add (he.mul (hm (testDy (testDy f))))).add
    (((hv.div_const _).mul (hm (testDx (testDx f)))).sub ((hv.div_const _).mul (hm (testDx f))))).add
      (((d.mrho.mul d.meta').mul hv.sqrt).mul (hm (testDy (testDx f))))

def PlanarEquation (d : Model) (μ : ProbabilityMeasure (ℝ × ℝ))
    (p : Cylinder → ℝ) (C : ℝ → ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  ∀ f : smoothCompactTests, Integrable (d.planar p f) (d.occupation p) ∧
    IntegrableOn (sliceAverage C (d.planar p f)) (Icc 0 d.T) ∧
    ∀ t ∈ Icc 0 d.T,
      (∫ z, f z ∂(C t : Measure (ℝ × ℝ))) - (∫ z, f z ∂(μ : Measure (ℝ × ℝ))) =
        ∫ s in Ioc 0 t, sliceAverage C (d.planar p f) s

theorem InteriorEquation.to_planar (h : InteriorEquation P μ Q p C)
    (hl : DensityLimit P pn p) (A : Target d) (B : Bounds P D) (hμ : P.Initial μ) :
    PlanarEquation d μ p C := by
  intro f
  have hh := h.planar_balance hl A B hμ f
  obtain ⟨_,hi,he⟩ := d.disintegrate h.measurable h.nonnegative h.density
    (d.planar_measurable h.measurable f) hh.rate
  exact ⟨hh.rate,hi,fun t ht => (hh.identity _ ht).trans (he _ ht).symm⟩

/-- All Eulerian conclusions under the model assumptions alone. -/
theorem calibrated_planar_existence (H : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ (Z : ScalarRealization H μ) (p : Cylinder → ℝ)
      (C : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      InteriorEquation P μ Z.Q p C ∧ PlanarEquation d μ p C ∧
      IsFiniteMeasure (d.occupation p) ∧
      d.occupation p = d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended p w)) ∧
      (∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = volume.withDensity
        (fun z => ENNReal.ofReal (d.extended p (t,z)))) ∧
      (∀ δ : ℝ, 0 < δ → ∀ r : ℝ, B.Allows r → Sobolev d (d.extended p) δ r) ∧
      Integrable P.action (d.occupation p) ∧ Integrable P.energy (d.occupation p) := by
  obtain ⟨Z,p,C,h,⟨pn,hl⟩,ho,hs,hr⟩ := calibrated_sobolev_existence H B μ hμ
  have := hl.finite_occupation
  obtain ⟨ha,he,_⟩ := hl.boundary_control B H h.measurable h.nonnegative hμ
    (h.lives d.T ⟨d.T_pos.le,le_rfl⟩) h.truncated
  exact ⟨Z,p,C,h,h.to_planar hl H B hμ,hl.finite_occupation,ho,hs,hr,ha,he⟩

end
end LSV.Interval
