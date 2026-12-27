/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PhysicalCurve
import LSV.Calibration.CIR.Strip
import LSV.Calibration.CIR.ProbeWeights
import LSV.Calibration.CIR.RootPairing

/-!
# Local price bounds and root integrability from the physical density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}


namespace Reference
variable (F : Reference D P μ)

theorem prices (S : Strip D) :
    ∃ l b : ℝ, 0 < l ∧ 0 < b ∧ ∀ z ∈ S.box, l ≤ F.q.q z ∧ F.q.q z ≤ b := by
  have hc : ContinuousOn F.q.q S.box := ((D.target P).scalar_regular F.equation F.q).joint.mono
    fun _ hz => ⟨S.date hz,mem_univ _⟩
  have hk := S.large
  have he : S.box.Nonempty := ⟨(S.δ,0),⟨le_rfl,S.before.le⟩,by
    simp only [mem_Icc]; constructor <;> linarith⟩
  obtain ⟨z,hz,hmin⟩ := S.compact.exists_isMinOn he hc
  obtain ⟨w,hw,hmax⟩ := S.compact.exists_isMaxOn he hc
  exact ⟨_,_,F.q.positive _ (S.date hz) z.2,F.q.positive _ (S.date hw) w.2,
    fun _ hv => ⟨hmin hv,hmax hv⟩⟩

theorem price_continuous (r R : ℝ) (hr : 0 < r) :
    ContinuousOn (fun z : Cylinder => F.q.q z.1) (D.box r R) :=
  ((D.target P).scalar_regular F.equation F.q).joint.comp continuous_fst.continuousOn
    (fun _ hz => ⟨⟨hr.trans_le hz.1.1.1,hz.1.1.2⟩,mem_univ _⟩)


namespace Curve
variable {F} (h : F.Curve)

theorem root_test (i : Axis) {f : Cylinder → ℝ} (hf : Interior D f) :
    Integrable (fun z => i.root P F.q.q h.p z*f z) (D.model P).cylinder := by
  have ha (t : D.Time) (x y : ℝ) (hy : 0 < y) : 0 < i.base P F.q.q ((t,x),y) :=
    mul_pos (F.q.positive _ t.2 _) (i.mass_pos P hy)
  have hg : MemLp (fun z => f z/√(i.base P F.q.q z)) 2 (D.model P).cylinder := by
    apply hf.square_div P (i.base_measurable P F.q.measurable) _ ha
    intro r R hr
    apply (F.price_continuous r R hr).mul
    cases i
    · exact continuousOn_const
    exact Sequence.power_continuous D r R hr _
  have hu : MemLp (fun z => √(i.law h.p z)) 2 (D.model P).cylinder := by
    cases i
    · simp only [Axis.law,← Physical.calibrated_eq D P]
      exact square_root h.calibrated.1 h.calibrated.2
    exact square_root h.density h.limit_nonnegative
  refine (square_product hu hg).congr ?_
  filter_upwards [Sequence.ae_interior D P] with z hz
  have hh : 0 < i.base P F.q.q z := ha ⟨_,hz.1⟩ _ _ hz.2
  rw [Axis.root,sqrt_div' _ hh.le]
  ring

end Curve
end Reference

end
end LSV.Calibration.CIR
