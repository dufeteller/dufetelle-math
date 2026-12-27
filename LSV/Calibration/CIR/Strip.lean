/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakEnergy

/-!
# Product measures on compact positive-time price strips
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)


structure Strip (D : Market) where
  δ : ℝ
  start : 0 < δ
  before : δ < D.T
  K : ℝ
  large : 0 < K

namespace Strip
variable (S : Strip D)

def box := Icc S.δ D.T ×ˢ Icc (-S.K) S.K
def time := (volume : Measure ℝ).restrict (Icc S.δ D.T)
def space := (volume : Measure ℝ).restrict (Icc (-S.K) S.K)
def area := S.time.prod S.space

instance time_finite : IsFiniteMeasure S.time := by unfold time; infer_instance
instance space_finite : IsFiniteMeasure S.space := by unfold space; infer_instance
instance area_finite : IsFiniteMeasure S.area := by unfold area; infer_instance

theorem compact : IsCompact S.box := isCompact_Icc.prod isCompact_Icc
theorem borel : MeasurableSet S.box := S.compact.measurableSet

theorem area_eq : S.area = volume.restrict S.box := by
  unfold area time space box
  rw [Measure.prod_restrict]
  rfl

theorem restrict_base (P : Parameters) : (D.model P).base.restrict S.box = S.area := by
  rw [Model.base,Measure.restrict_restrict S.borel,inter_eq_left.mpr,S.area_eq]
  exact fun z hz => ⟨⟨S.start.le.trans hz.1.1,hz.1.2⟩,mem_univ _⟩

theorem le_base (P : Parameters) : S.area ≤ (D.model P).base :=
  (S.restrict_base P).symm.le.trans Measure.restrict_le_self

theorem ae : ∀ᵐ z ∂S.area, z ∈ S.box := by
  rw [S.area_eq]
  exact ae_restrict_mem S.borel

theorem date {z} (hz : z ∈ S.box) : z.1 ∈ Ioc 0 D.T :=
  ⟨S.start.trans_le hz.1.1,hz.1.2⟩

theorem prices {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → smoothCompactTests}
    (F : Sequence D P μ φ) :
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

end Strip

end
end LSV.Calibration.CIR
