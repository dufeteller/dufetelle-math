/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Envelope
import LSV.Calibration.V5.Frozen
import LSV.Calibration.V5.MomentEquation

/-!
# Matching the power of the optimized dual with the integrated rate
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ}

namespace Band
variable (W : Band P ι) (J : Stage.Projection W.A Z ε) (φ : ι → smoothCompactTests)
  (hφ : W.A.test = fun i => boundedTest (φ i))
  (B : Bounds P D) (H : Target d)

def optimizer (m : ℝ → ι → ℝ) (s : ℝ) := J.θ (W.date s,m s)

def power (m : ℝ → ι → ℝ) (s : ℝ) :=
  (W.family s).totalRate φ (W.optimizer J m s) (Z.Q s)

theorem optimizer_continuous {m : ℝ → ι → ℝ} (hm : Continuous m) :
    Continuous (W.optimizer J m) :=
  J.continuous.comp ((W.time_continuous.subtype_mk _).prodMk hm)

omit [Fintype ι] in
theorem date_eq {s : ℝ} (hs : s ∈ Icc W.τ d.T) :
    W.date s = ⟨s,W.hτ.1.trans_le hs.1,hs.2⟩ :=
  Subtype.ext (W.time_eq hs)

include hφ B H in
theorem power_eq (m : ℝ → ι → ℝ) {s : ℝ} (hs : s ∈ Icc W.τ d.T) :
    W.power J φ m s =
    (∑ i, W.optimizer J m s i * J.rate φ s (m s) i) -
      W.frozenRate Z.Q s (W.optimizer J m s) := by
  let v := W.optimizer J m s
  let A := W.family s
  let Q := Z.Q s
  have ht : s ∈ Ioc 0 d.T := ⟨W.hτ.1.trans_le hs.1,hs.2⟩
  have he (i : ι) : J.rate φ s (m s) i =
      ∫ x, A.generator (φ i) (A.input v x) ∂(Q : Measure ℝ) := by
    unfold Stage.Projection.rate
    simp only [ht,dite_true]
    dsimp only [v,optimizer,A,Stage.input,family]
    rw [W.date_eq hs]
    rfl
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => v i * A.generator (φ i) (A.input v x)) (Q : Measure ℝ) :=
    ((A.generator_regular W.large B H (φ i)).integrable ⟨A.t,A.ht⟩ v _).const_mul _
  have ht' := A.timePart_integrable φ hφ v W.large Q
  have hs' := A.scalarPart_integrable φ hφ v Q H
  have hp : d.priceAverage Z.Q (fun x => W.spatial (s,v,x)) s =
      ∫ x, A.scalarPart v x ∂(Q : Measure ℝ) := by
    unfold Data.priceAverage
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change d.a (s,x)/2 * W.spatial (s,v,x) = _
    unfold Stage.scalarPart
    have hh : A.t = s := W.time_eq hs
    rw [hh]
    rfl
  have hu : (∫ x, W.temporal (s,v,x) ∂(Q : Measure ℝ)) =
      -(∫ x, A.timePart v x ∂(Q : Measure ℝ)) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => W.temporal_formula (s,v,x))
  change (∫ x, A.supply φ v x ∂(Q : Measure ℝ)) =
    (∑ i, v i * J.rate φ s (m s) i) - W.frozenRate Z.Q s v
  unfold Stage.supply frozenRate
  rw [integral_sub ((integrable_finsetSum _ hi).fun_add ht') hs',
    integral_add (integrable_finsetSum _ hi) ht',integral_finsetSum _ hi,hp,hu]
  simp_rw [he,integral_const_mul]
  ring

end Band
end
end LSV.Calibration.V5
