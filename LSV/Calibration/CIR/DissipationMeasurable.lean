/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedBudget

/-!
# Measurability of the Fisher energies in temperature, dual variable and price
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

theorem jet_joint (φ : ι → smoothCompactTests) :
    Continuous (fun z : Inputs ι × ℝ => jet φ z.1 z.2) := by
  have hc (i : ι) := (φ i).property.1.continuous
  unfold jet
  fun_prop

theorem logRatio_measurable :
    Measurable (fun z : Inputs ι × ℝ => A.logRatio z.1 z.2) :=
  (A.u_measurable.div ((A.continuous_L.measurable.comp measurable_fst).mul
    (measurable_snd.pow_const _))).log

theorem measurable_I (B : Barrier A.P A.U) (hp : B.Polynomial) :
    Measurable (fun w => A.I w B) := by
  have hw : Measurable (fun z : Inputs ι × ℝ => A.U.mode.w z.2) :=
    A.U.mode.measurable.comp measurable_snd
  have hy : Measurable (fun z : Inputs ι × ℝ => A.testY z.1 B z.2) :=
    ((jet_joint (V5.dy ∘ A.test)).measurable.sub (hp.first.measurable.comp measurable_snd)).div
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
  have hg : Measurable (fun z : Inputs ι × ℝ => A.g z.1 B z.2) :=
    (hy.sub ((A.U.mode.first_growth.measurable.comp measurable_snd).mul
      A.logRatio_measurable)).div hw
  have h := A.u_measurable.mul ((measurable_snd.mul hw).mul (hg.pow_const 2))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

def slopeAt (w : Inputs ι) := (A.horizontal w.1 w.2.1).slope w.2.2
def shiftAt (w : Inputs ι) := (A.horizontal w.1 w.2.1).shift w.2.2

theorem slopeAt_measurable : Measurable (fun z : Inputs ι × ℝ => A.slopeAt z.1 z.2) := by
  have he (z : Inputs ι × ℝ) : A.slopeAt z.1 z.2 =
      (jet (Interval.testDx ∘ A.test) z.1 z.2 - A.slopeX z.1) /
        (z.1.1.val*A.U.mode.w z.2) := by
    rw [← A.dx_eq]
    rfl
  simp_rw [he]
  exact ((jet_joint _).measurable.sub (A.continuous_slopeX.measurable.comp measurable_fst)).div
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul
      (A.U.mode.measurable.comp measurable_snd))

theorem bias_measurable : Measurable A.bias := by
  have hs : Measurable A.shiftAt :=
    ((A.u_measurable.mul A.slopeAt_measurable).stronglyMeasurable.integral_prod_right'
      (ν := ray)).measurable
  have hf := A.slopeAt_measurable.sub (hs.comp measurable_fst)
  have hx := ((A.u_measurable.mul measurable_snd).mul hf).stronglyMeasurable.integral_prod_right'
    (ν := ray)
  exact hs.neg.sub (hx.measurable.div A.M_continuous.measurable)

theorem measurable_X : Measurable A.X := by
  have hx : Measurable (fun z : Inputs ι × ℝ => A.xScore z.1 z.2) := by
    simp_rw [xScore,Curve.H_eq]
    exact A.slopeAt_measurable.add (A.bias_measurable.comp measurable_fst)
  have h := A.u_measurable.mul ((measurable_snd.mul
    (A.U.mode.measurable.comp measurable_snd)).mul (hx.pow_const 2))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable.div
    A.M_continuous.measurable

theorem measurable_dissipation (B : Barrier A.P A.U) (hp : B.Polynomial) :
    Measurable (fun w => A.dissipation w B) :=
  (A.measurable_X.add ((A.continuous_L.measurable.div A.M_continuous.measurable).mul
    (A.bias_measurable.pow_const 2))).add (A.measurable_I B hp)

end Stage

end
end LSV.Calibration.CIR
