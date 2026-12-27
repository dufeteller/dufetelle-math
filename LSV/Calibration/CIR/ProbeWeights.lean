/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorProbe

/-!
# Square integrability of the two dual tests away from the boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


theorem price_continuous (r R : ℝ) (hr : 0 < r) :
    ContinuousOn (fun z : Cylinder => F.q.q z.1) (D.box r R) :=
  ((D.target P).scalar_regular F.equation F.q).joint.comp continuous_fst.continuousOn
    (fun _ hz => ⟨⟨hr.trans_le hz.1.1.1,hz.1.1.2⟩,mem_univ _⟩)

theorem power_continuous (D : Market) (r R : ℝ) (hr : 0 < r) (p : ℝ) :
    ContinuousOn (fun z : Cylinder => z.2^p) (D.box r R) :=
  continuous_snd.continuousOn.rpow_const (fun _ hz => Or.inl (hr.trans_le hz.2.1).ne')

theorem base_square (i : Axis) {f : Cylinder → ℝ} (hf : Interior D f) :
    MemLp (fun z => f z/√(i.base P F.q.q z)) 2 (D.model P).cylinder := by
  apply hf.square_div P (i.base_measurable P F.q.measurable) _ (F.base_pos i)
  intro r R hr
  apply (F.price_continuous r R hr).mul
  cases i
  · exact continuousOn_const
  exact power_continuous D r R hr _

theorem weight_square (i : Axis) {f : Cylinder → ℝ} (hf : Interior D f) :
    MemLp (fun z => f z/√(i.weight P F.q.q F.m F.U.mode z)) 2 (D.model P).cylinder := by
  apply hf.square_div P (i.weight_measurable P F.q.measurable F.m F.U.mode) _ (F.weight_pos i)
  intro r R hr
  have hw : ContinuousOn (fun z : Cylinder => F.U.mode.w z.2) (D.box r R) := by
    apply ContinuousOn.comp (s := D.box r R) (t := Ioi (0:ℝ)) _ continuous_snd.continuousOn
      (fun z hz => hr.trans_le hz.2.1)
    exact fun y hy => (F.U.mode.derivative hy).continuousAt.continuousWithinAt
  have ht : ContinuousOn (fun z : Cylinder => z.1.1^F.m) (D.box r R) :=
    ((continuous_fst.comp continuous_fst).pow _).continuousOn
  apply (ht.mul (F.price_continuous r R hr)).mul
  apply continuousOn_const.mul
  cases i
  · exact hw
  exact hw.mul (power_continuous D r R hr _)

end Sequence

end
end LSV.Calibration.CIR
