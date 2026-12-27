/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TiltedPrice
import LSV.Interval.CompactSections
import LSV.Interval.ScalarScores

/-!
# Price integration by parts at a fixed positive time

The zero-mean correction is the derivative of q a (tiltedDx - firstMean)
divided by q. We only differentiate the three factors once. There is no
derivative of the price score, the correlation or the factor volatility.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {H : Target d}

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def priceCorrection (D : Directions d) (H : Target d) (x S : ℝ) :=
  (H.ax (A.t,x) + d.a (A.t,x)*S) * A.shift φ v x + d.a (A.t,x) * A.shiftRate φ v D x

include hφ in
theorem price_parts (Z : ScalarRealization H μ) (ht : A.t ∈ Ioc 0 d.T)
    (h : B.PriceTime A.t)
    (ha : SectionDerivative univ (fun x => d.a (A.t,x)) (fun x => H.ax (A.t,x))) :
    let r := fun x => A.priceCorrection φ v D H x (Z.density.score (A.t,x))
    Integrable r (Z.Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Z.Q A.t : Measure ℝ)) = 0 := by
  let q := Z.density
  let r := fun x => A.priceCorrection φ v D H x (q.score (A.t,x))
  have hq : SectionDerivative univ (fun x => q.q (A.t,x))
      (fun x => q.q (A.t,x) * q.score (A.t,x)) := by
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,EventuallyEq.rfl,Z.price_derivative ht⟩
  have hd : SectionDerivative univ
      (fun x => q.q (A.t,x) * d.a (A.t,x) * A.shift φ v x)
      (fun x => q.q (A.t,x) * r x) := by
    refine ((hq.mul ha).mul (A.shift_section φ hφ v h)).replace EventuallyEq.rfl
      (ae_of_all _ fun x => ?_)
    dsimp only [r,priceCorrection]
    ring
  obtain ⟨hi,he⟩ := hd.compact_integral ((A.shift_compact φ v).mul_left
    (f := fun x => q.q (A.t,x) * d.a (A.t,x)))
  have hm := (q.continuous _ ht).measurable.aemeasurable (μ := volume)
  have hn (x : ℝ) := (q.positive _ ht x).le
  change Integrable r (Z.Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Z.Q A.t : Measure ℝ)) = 0
  rw [← q.law A.t ht,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_ofReal _ _ hm (ae_of_all _ hn)]
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using And.intro hi he

end Family
end
end LSV.Interval
