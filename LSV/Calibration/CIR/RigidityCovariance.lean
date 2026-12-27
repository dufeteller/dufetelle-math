/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityShares

/-!
# Identification of the size-biased law from the covariance identity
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


/-- Γ uses the orientation (biased draw, ordinary draw). In (43) it is
r times the possibly infinite measure used there. -/
structure Coupled (K S : Measure ℝ) (Γ : Measure (ℝ × ℝ)) : Prop where
  ordinary : Lives K
  biased : Lives S
  first : Γ.fst = S
  second : Γ.snd = K
  symmetry : Γ + Γ.map Prod.swap = S.prod K + K.prod S
  orientation : Γ = tilt (Γ + Γ.map Prod.swap) leftShare

namespace Coupled
variable [IsProbabilityMeasure K] [IsProbabilityMeasure S] (h : Coupled K S Γ)

omit [IsProbabilityMeasure K] [IsProbabilityMeasure S] in
include h in
theorem weighted_identity :
    Γ = tilt (S.prod K) leftShare + tilt (K.prod S) leftShare := by
  calc
    Γ = _ := h.orientation
    _ = _ := by rw [h.symmetry,tilt,withDensity_add_measure]; rfl

include h in
theorem balanced :
    (tilt (K.prod S) leftShare).fst = (tilt (S.prod K) rightShare).fst ∧
    (tilt (K.prod S) leftShare).snd = (tilt (S.prod K) rightShare).snd := by
  have := (finite_share h.biased h.ordinary).1
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := congrArg Measure.fst (shares h.biased h.ordinary)
  have h₄ := congrArg Measure.snd (shares h.biased h.ordinary)
  rw [h.weighted_identity,Measure.fst_add] at h₁
  rw [h.weighted_identity,Measure.snd_add] at h₂
  rw [Measure.fst_add,Measure.fst_prod] at h₃
  rw [Measure.snd_add,Measure.snd_prod] at h₄
  exact ⟨cancel (h₁.trans h₃.symm),cancel (h₂.trans h₄.symm)⟩

include h in
theorem size_bias (hi : Integrable id K) :
    tilt K id = ENNReal.ofReal (∫ y, y ∂K) • S := by
  have hn := h.ordinary
  have hm : (tilt K id) univ = ENNReal.ofReal (∫ y, y ∂K) := by
    rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hi (hn.mono fun _ hy => hy.le)).symm
  have : IsFiniteMeasure (tilt K id) := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  have := (finite_share h.ordinary h.biased).1
  have := (finite_share h.biased h.ordinary).2
  have hp : Lives (tilt K id + S) := ae_add_measure_iff.mpr
    ⟨(withDensity_absolutelyContinuous _ _).ae_le hn,h.biased⟩
  have hk : ∀ᵐ z ∂(tilt K id + S).prod (tilt K id + S), 0 < reciprocal z :=
    (support hp hp).mono fun _ hz => inv_pos.mpr (add_pos hz.1 hz.2)
  have he := proportional reciprocal_meas hk (first_product hn) (second_product hn)
    h.balanced.1 h.balanced.2
  rwa [measure_univ,one_smul,hm] at he

include h in
/-- The covariance identity determines the biased marginal and forces the
product law. All measures in this formulation are finite. -/
theorem independent (hi : Integrable id K) : Γ = S.prod K := by
  have he : (tilt K id).prod S = S.prod (tilt K id) := by
    rw [h.size_bias hi,Measure.prod_smul_left,Measure.prod_smul_right]
  have hw : tilt (K.prod S) leftShare = tilt (S.prod K) rightShare := by
    rw [← first_product h.ordinary,← second_product h.ordinary,he]
  rw [h.weighted_identity,hw,shares h.biased h.ordinary]

end Coupled


end Rigidity

end
end LSV.Calibration.CIR
