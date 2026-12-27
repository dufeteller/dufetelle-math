/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PastKernel

/-!
# Passing to the limit under restriction to a past event
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

open LSV.Interval (Profile kernelWeight convolved DominatedLimit)
open LSV.Interval.FactorKernel
variable {s t : ℝ} {W : PastEvent d.scalarModel p C s t}

namespace BarrierTest
variable (J : BarrierTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)
  (b : Bump) (a : ℝ)

variable {F A : Point → ℝ} {Fn An : ℕ → Point → ℝ}

theorem pass_limit {W : PastEvent d.scalarModel p C s t} (h : ∀ n, W.Identity (Fn n) (An n))
    (hm : ∀ n, Measurable (Fn n) ∧ Measurable (An n))
    (ht : ∀ r ∈ Icc 0 d.T,
      DominatedLimit (C r : Measure (ℝ × ℝ)) (fun n z => Fn n (r,z)) (fun z => F (r,z)))
    (ha : DominatedLimit (d.scalarModel.occupation p) An A) : W.Identity F A ∧ Integrable A (d.scalarModel.occupation p) := by
  have aux {Ω : Type} [MeasurableSpace Ω] {ν η : Measure Ω}
      {g : ℕ → Ω → ℝ} {f : Ω → ℝ} (hle : ν ≤ η) (hd : DominatedLimit η g f)
      (hi : ∀ n, Measurable (g n)) :
      Tendsto (fun n => ∫ z, g n z ∂ν) atTop (𝓝 (∫ z, f z ∂ν)) := by
    obtain ⟨b,hb',hg⟩ := hd
    exact (DominatedLimit.integral (ν := ν) (fn := g) (f := f)
      ⟨b,hb'.mono_measure hle,ae_mono hle hg⟩ (fun n => (hb'.mono_measure hle).mono' (hi n).aestronglyMeasurable
        (ae_mono hle (hg.mono fun _ hz => hz.1 n)))).2
  have h₀ := aux W.left_le (ht s W.start) (fun n => (hm n).1.comp (measurable_const.prodMk measurable_id))
  have h₁ := aux W.right_le (ht t W.stop) (fun n => (hm n).1.comp (measurable_const.prodMk measurable_id))
  refine ⟨tendsto_nhds_unique ((h₁.sub h₀).congr' (Eventually.of_forall h))
    (aux W.middle_le ha fun n => (hm n).2),?_⟩
  refine (ha.integral fun n => ?_).1
  obtain ⟨b,hb,hg⟩ := ha
  exact hb.mono' (hm n).2.aestronglyMeasurable (hg.mono fun _ hz => hz.1 n)


theorem convolved_measurable {u : ℝ × ℝ → ℝ} (hu : Measurable u) (b : Bump) :
    Measurable (convolved b u) := by
  have hm : Measurable (fun z : Point × ℝ => u (z.1.1,z.2) * kernel b (z.1.2.2-z.2)) :=
    (hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((smooth b).continuous.measurable.comp
        (((measurable_snd.comp measurable_snd).comp measurable_fst).sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def productRate (w : Point) :=
  J.ut (Potential.ty w) * f w.2 + (J.u (Potential.ty w) * d.action p f w +
    J.uy (Potential.ty w) * d.transport p f w + J.uyy (Potential.ty w) * d.curvature f w)

theorem measurable_rates (h : Equation H B μ Q p C) :
    (Measurable (fun w : Point => J.u (Potential.ty w) * f w.2) ∧
      Measurable (J.productRate p f)) ∧
    (Measurable (fun w : Point => convolved b J.u w * f w.2) ∧
      Measurable (J.smoothedRate p f b)) := by
  have hf (g : smoothCompactTests) : Measurable (fun w : Point => g w.2) :=
    g.property.1.continuous.measurable.comp measurable_snd
  have h₁ := d.action_measurable h.measurable f
  have h₂ : Measurable (d.transport p f) :=
    ((d.mb.mul (hf f)).add ((d.meta'.pow_const (2:ℕ)).mul (hf (dy f)))).add
      ((d.entries_measurable p h.measurable 1).mul (hf (dx f)))
  have h₃ : Measurable (d.curvature f) :=
    ((d.meta'.pow_const (2:ℕ)).div_const (2:ℝ)).mul (hf f)
  have ht : Measurable Potential.ty := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine ⟨⟨(J.value.measurable.comp ht).mul (hf f),?_⟩,
    ⟨(convolved_measurable J.value.measurable b).mul (hf f),?_⟩⟩
  · exact ((J.time.measurable.comp ht).mul (hf f)).add
      ((((J.value.measurable.comp ht).mul h₁).add ((J.first.measurable.comp ht).mul h₂)).add
        ((J.second.measurable.comp ht).mul h₃))
  exact ((convolved_measurable J.time.measurable b).mul (hf f)).add
    ((((convolved_measurable J.value.measurable b).mul h₁).add
      ((convolved_measurable J.first.measurable b).mul h₂)).add
      ((convolved_measurable J.second.measurable b).mul h₃))

end BarrierTest
end
end LSV.Calibration.V5
