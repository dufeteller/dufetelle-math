/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityInverse
import LSV.Calibration.CIR.RigidityConstant

/-!
# Rigidity of the conditional law and the mean under polarised covariance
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


open ProbabilityTheory
variable {Y : Measure α} [IsProbabilityMeasure Y] {κ σ : Kernel α ℝ}
  [IsMarkovKernel κ] [IsMarkovKernel σ] {m : α → ℝ}


/-- Section 7.8. The state variable may contain more data than the
conditional law and its mean. The assertion is simultaneous in the three
coordinates and assumes only a first moment of the barycentre. -/
theorem Covariance.rigidity (hv : Covariance Y κ σ)
    (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ))
    (hm : Measurable m) :
    ∀ᵐ z ∂Y, κ z = Y.bind κ ∧ m z = (∫ y, y ∂Y.bind κ) ∧ σ z = Y.bind σ := by
  have hc := hv.coupled h
  have hp : 0 < ∫ y, y ∂Y.bind κ := by
    have hn : 0 ≤ᵐ[Y.bind κ] id := hc.ordinary.mono fun _ hy => hy.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    obtain ⟨z,hz,hz'⟩ := (hz.and hc.ordinary).exists
    exact hz'.ne' hz
  have H : Bias (Y.bind κ) (Y.bind σ) (∫ y, y ∂Y.bind κ) :=
    ⟨hc.ordinary,hp,hc.size_bias hi⟩
  filter_upwards [h,hv.constant_biased h hi hm] with z hz hs
  rw [hs] at hz
  have he := hz.identify H
  exact ⟨he.1,he.2,hs⟩

/-- If the state is determined by the ordinary law and its mean, the
mixture itself is a point mass. -/
theorem Covariance.dirac (hv : Covariance Y κ σ)
    (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ))
    (hm : Measurable m)
    (hinj : ∀ x y, κ x = κ y → m x = m y → x = y) :
    ∃ z, Y = Measure.dirac z := by
  have he := hv.rigidity h hi hm
  obtain ⟨z,hz⟩ := he.exists
  have hall : ∀ᵐ x ∂Y, x = z :=
    he.mono fun x hx => hinj x z (hx.1.trans hz.1.symm) (hx.2.1.trans hz.2.1.symm)
  refine ⟨z,?_⟩
  calc
    Y = Y.map id := Measure.map_id.symm
    _ = Y.map (fun _ => z) := Measure.map_congr hall
    _ = Measure.dirac z := by rw [Measure.map_const,measure_univ,one_smul]


end Rigidity

end
end LSV.Calibration.CIR
