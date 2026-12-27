/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PrimitiveTest

/-!
# Testing the law restricted to an event in the past

For a fixed event at time s, the endpoint laws are subprobabilities
and the occupation on (s,t] is dominated by the full occupation.
All convolution and domination estimates can thus be used unchanged.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


structure PastEvent (d : Model) (p : Cylinder → ℝ) (C : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (s t : ℝ) where
  left : Measure (ℝ × ℝ)
  right : Measure (ℝ × ℝ)
  middle : Measure Point
  start : s ∈ Icc 0 d.T
  stop : t ∈ Icc 0 d.T
  left_le : left ≤ (C s : Measure (ℝ × ℝ))
  right_le : right ≤ (C t : Measure (ℝ × ℝ))
  middle_le : middle ≤ d.occupation p

variable {s t : ℝ} {W : PastEvent d p C s t}

namespace PastEvent

def Identity (W : PastEvent d p C s t) (F A : Point → ℝ) : Prop :=
  (∫ z, F (t,z) ∂W.right) - (∫ z, F (s,z) ∂W.left) = ∫ w, A w ∂W.middle

def Tests (W : PastEvent d p C s t) : Prop :=
  ∀ (f : InteriorTest d) (u v : ℝ → ℝ), Measurable u → Measurable v →
    ContinuousOn v (Icc 0 d.T) →
    (∀ r ∈ Icc 0 d.T, HasDerivWithinAt u (v r) (Icc 0 d.T) r) →
    W.Identity (fun w => u w.1 * f.φ w.2)
      (fun w => v w.1 * f.φ w.2 + u w.1 * f.action p w)

variable {F A : Point → ℝ} {Fn An : ℕ → Point → ℝ}

theorem Identity.congr {G R : Point → ℝ} (h : W.Identity F A)
    (he : ∀ w : Point, w.1 ∈ Icc 0 d.T → F w = G w) (ha : A =ᵐ[d.occupation p] R) :
    W.Identity G R := by
  have hh (r : ℝ) (hr : r ∈ Icc 0 d.T) : (fun z => F (r,z)) = (fun z => G (r,z)) :=
    funext fun _ => he _ hr
  unfold Identity
  rw [← hh _ W.start,← hh _ W.stop,← integral_congr_ae (ae_mono W.middle_le ha)]
  exact h

theorem limit (h : ∀ n, W.Identity (Fn n) (An n))
    (hb : ∀ n, Balance d μ C (d.occupation p) (Fn n) (An n))
    (ht : ∀ r ∈ Icc 0 d.T,
      DominatedLimit (C r : Measure (ℝ × ℝ)) (fun n z => Fn n (r,z)) (fun z => F (r,z)))
    (ha : DominatedLimit (d.occupation p) An A) : W.Identity F A := by
  have aux {Ω : Type} [MeasurableSpace Ω] {ν η : Measure Ω}
      {g : ℕ → Ω → ℝ} {f : Ω → ℝ} (hle : ν ≤ η) (hd : DominatedLimit η g f)
      (hi : ∀ n, Integrable (g n) η) :
      Tendsto (fun n => ∫ z, g n z ∂ν) atTop (𝓝 (∫ z, f z ∂ν)) := by
    obtain ⟨b,hb',hg⟩ := hd
    exact (DominatedLimit.integral (ν := ν) (fn := g) (f := f)
      ⟨b,hb'.mono_measure hle,ae_mono hle hg⟩ (fun n => (hi n).mono_measure hle)).2
  have h₀ := aux W.left_le (ht s W.start) (fun n => (hb n).endpoint _ W.start)
  have h₁ := aux W.right_le (ht t W.stop) (fun n => (hb n).endpoint _ W.stop)
  exact tendsto_nhds_unique ((h₁.sub h₀).congr' (Eventually.of_forall h))
    (aux W.middle_le ha fun n => (hb n).rate)

theorem average [IsFiniteMeasure (d.occupation p)]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {f a : ℝ → Point → ℝ}
    (h : ∀ᵐ y ∂ν, W.Identity (f y) (a y))
    (ht : ∀ r ∈ Icc 0 d.T, Integrable (fun z => f z.1 (r,z.2)) (ν.prod (C r : Measure (ℝ × ℝ))))
    (ha : Integrable (fun z => a z.1 z.2) (ν.prod (d.occupation p))) :
    W.Identity (fun w => ∫ y, f y w ∂ν) (fun w => ∫ y, a y w ∂ν) := by
  have : IsFiniteMeasure W.left := isFiniteMeasure_of_le _ W.left_le
  have : IsFiniteMeasure W.right := isFiniteMeasure_of_le _ W.right_le
  have : IsFiniteMeasure W.middle := isFiniteMeasure_of_le _ W.middle_le
  have h₀ := (ht s W.start).mono_measure (Measure.prod_mono le_rfl W.left_le)
  have h₁ := (ht t W.stop).mono_measure (Measure.prod_mono le_rfl W.right_le)
  have hi := ha.mono_measure (Measure.prod_mono le_rfl W.middle_le)
  unfold Identity
  rw [← integral_prod_symm _ h₁,← integral_prod_symm _ h₀,← integral_prod_symm _ hi,
    integral_prod _ h₁,integral_prod _ h₀,integral_prod _ hi,
    ← integral_sub h₁.integral_prod_left h₀.integral_prod_left]
  exact integral_congr_ae h

end PastEvent
end
end LSV.Interval
