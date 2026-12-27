/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityProduct

/-!
# The two orientations of the covariance measure in (43)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}


variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}

def Lives (K : Measure ℝ) := ∀ᵐ r ∂K, 0 < r

def reciprocal (z : ℝ × ℝ) := (z.1+z.2)⁻¹
def leftShare (z : ℝ × ℝ) := z.1/(z.1+z.2)
def rightShare (z : ℝ × ℝ) := z.2/(z.1+z.2)


theorem left_meas : Measurable leftShare := by unfold leftShare; fun_prop
theorem right_meas : Measurable rightShare := by unfold rightShare; fun_prop
theorem reciprocal_meas : Measurable reciprocal := by unfold reciprocal; fun_prop

theorem support [SFinite K] [SFinite S] (ha : Lives K) (hb : Lives S) :
    ∀ᵐ z ∂K.prod S, 0 < z.1 ∧ 0 < z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae hb)

theorem shares [SFinite K] [SFinite S] (ha : Lives K) (hb : Lives S) :
    tilt (K.prod S) leftShare + tilt (K.prod S) rightShare = K.prod S := by
  unfold tilt
  rw [← withDensity_add_left left_meas.ennreal_ofReal]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [support ha hb] with z hz
  obtain ⟨hl,hr⟩ := hz
  rw [Pi.add_apply,leftShare,rightShare,← ENNReal.ofReal_add (by positivity)
    (by positivity),← add_div,div_self (by positivity),ENNReal.ofReal_one,Pi.one_apply]

theorem finite_share [IsFiniteMeasure K] [IsFiniteMeasure S] (ha : Lives K) (hb : Lives S) :
    IsFiniteMeasure (tilt (K.prod S) leftShare) ∧ IsFiniteMeasure (tilt (K.prod S) rightShare) := by
  have he := shares ha hb
  exact ⟨isFiniteMeasure_of_le _ ((le_add_of_nonneg_right bot_le).trans he.le),
    isFiniteMeasure_of_le _ ((le_add_of_nonneg_left bot_le).trans he.le)⟩

theorem first_product [SFinite S] (ha : Lives K) :
    tilt ((tilt K id).prod S) reciprocal = tilt (K.prod S) leftShare := by
  unfold tilt
  erw [prod_withDensity_left measurable_id.ennreal_ofReal,
    ← withDensity_mul _ (measurable_fst.ennreal_ofReal) reciprocal_meas.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with z h
  simp only [Pi.mul_apply,leftShare,reciprocal,div_eq_mul_inv,ENNReal.ofReal_mul h.le]

theorem second_product [SFinite K] [SFinite S] (ha : Lives K) :
    tilt (S.prod (tilt K id)) reciprocal = tilt (S.prod K) rightShare := by
  unfold tilt
  erw [prod_withDensity_right measurable_id.ennreal_ofReal,
    ← withDensity_mul _ (measurable_snd.ennreal_ofReal) reciprocal_meas.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z h
  simp only [Pi.mul_apply,rightShare,reciprocal,div_eq_mul_inv,ENNReal.ofReal_mul h.le]


end Rigidity

end
end LSV.Calibration.CIR
