/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityPair

/-!
# Proportionality from equality of weighted product marginals
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {J J' L : Measure (α × α)} {k : α × α → ℝ}


theorem tilt_commute {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    tilt (tilt A f) g = tilt (tilt A g) f := by
  unfold tilt
  rw [← withDensity_mul _ hf.ennreal_ofReal hg.ennreal_ofReal,mul_comm,
    withDensity_mul _ hg.ennreal_ofReal hf.ennreal_ofReal]

theorem tilt_product [IsFiniteMeasure A] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ f x) :
    (tilt A f).prod (tilt A g) = tilt (A.prod A) (fun z => f z.1*g z.2) := by
  unfold tilt
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
  simp only [ENNReal.ofReal_mul (hn _)]

/-- A strictly positive weight is enough. It need not be bounded, and the
unweighted laws need not be mutually absolutely continuous. -/
theorem proportional [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure J] [IsFiniteMeasure J'] (hk : Measurable k)
    (hpos : ∀ᵐ z ∂(A+B).prod (A+B), 0 < k z)
    (ha : tilt (A.prod B) k = J) (hb : tilt (B.prod A) k = J')
    (hf : J.fst = J'.fst) (hs : J.snd = J'.snd) :
    B univ • A = A univ • B := by
  obtain ⟨p,hp,hr,hA,hB⟩ := split A B
  have hh : Measurable (fun x => 1-p x) := measurable_const.sub hp
  have hu : tilt ((A+B).prod (A+B)) (forward p) = A.prod B :=
    (tilt_product hp hh (fun x => (hr x).1)).symm.trans (by rw [hA,hB])
  have hv : tilt ((A+B).prod (A+B)) (backward p) = B.prod A :=
    (tilt_product hh hp (fun x => sub_nonneg.mpr (hr x).2)).symm.trans (by rw [hA,hB])
  have he : ∀ᵐ z ∂tilt ((A+B).prod (A+B)) k, p z.1 = p z.2 := by
    refine square_zero hp hr ?_ ?_ hf hs
    · rw [tilt_commute hk (by unfold forward; fun_prop),hu,ha]
    · rw [tilt_commute hk (by unfold backward; fun_prop),hv,hb]
  have hw : A.prod B = B.prod A := by
    refine hu.symm.trans ((withDensity_congr_ae ?_).trans hv)
    filter_upwards [(ae_withDensity_iff hk.ennreal_ofReal).mp he,hpos] with z h hz
    simp only [forward,backward,h (ENNReal.ofReal_pos.mpr hz).ne',mul_comm]
  simpa only [Measure.map_fst_prod] using congrArg (Measure.map Prod.fst) hw


end Rigidity

end
end LSV.Calibration.CIR
