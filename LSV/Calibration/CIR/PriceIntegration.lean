/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceProbe
import LSV.Calibration.CIR.Score

/-!
# Integration by parts for the scalar price flux against compact C¹ currents
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity d.T Q)

def change (f : ℝ → ℝ) (a j x : ℝ) := (j-a)*f x + a*deriv f x

theorem parts {s : ℝ} (ht : s ∈ Ioc 0 d.T)
    (hs : SectionDerivative univ (fun x => d.a (s,x)*q.q (s,x))
      (fun x => q.q (s,x)*J d q (s,x)-d.a (s,x)*q.q (s,x)))
    {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    let r := fun x => change f (d.a (s,x)) (J d q (s,x)) x
    Integrable r (Q s : Measure ℝ) ∧ (∫ x, r x ∂(Q s : Measure ℝ)) = 0 := by
  intro r
  have hf : SectionDerivative univ f (deriv f) :=
    ⟨f,EventuallyEq.rfl,fun _ _ _ _ => hc.contDiffOn.absolutelyContinuousOnInterval,
      ae_of_all _ fun x => (hc.differentiable one_ne_zero x).hasDerivAt⟩
  have hd : SectionDerivative univ (fun x => d.a (s,x)*q.q (s,x)*f x)
      (fun x => q.q (s,x)*r x) := by
    refine (hs.mul hf).replace EventuallyEq.rfl (ae_of_all _ fun x => ?_)
    dsimp only [r,change]
    ring
  obtain ⟨hi,he⟩ := hd.compact_integral (hk.mul_left (f := fun x => d.a (s,x)*q.q (s,x)))
  have hm := (q.continuous _ ht).measurable.aemeasurable (μ := volume)
  have hn (x : ℝ) := (q.positive _ ht x).le
  rw [← q.law s ht,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_ofReal _ _ hm (ae_of_all _ hn)]
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using And.intro hi he

end Score

end
end LSV.Calibration.CIR
