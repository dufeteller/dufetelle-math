/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBudget

/-!
# Conditional dispersion controls the regular quotient and the weighted flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}

variable {M J X ℒ G : Ω → ℝ} {a x y z : ℝ}


def gate (y : ℝ) := y/(1+y)

theorem gate_range (hy : 0 ≤ y) : gate y ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hy (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

theorem gate_le (hy : 0 ≤ y) : gate y ≤ y := div_le_self hy (by linarith)

theorem conditional_cauchy {Y : Ω → ℝ} (hy : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hi : Integrable Y μ) (hj : Integrable (fun z => Y z^2) μ)
    (hg : Integrable (fun z => gate (Y z)) μ)
    (hp : 0 < ∫ z, gate (Y z) ∂μ) :
    (∫ z, Y z ∂μ)^2 ≤ (∫ z, gate (Y z) ∂μ)*((∫ z, Y z ∂μ)+(∫ z, Y z^2 ∂μ)) := by
  let L := ∫ z, gate (Y z) ∂μ
  let m := ∫ z, Y z ∂μ
  have hh : ∀ᵐ z ∂μ, 2*m*L*Y z ≤ m^2*gate (Y z)+L^2*(Y z+Y z^2) := by
    filter_upwards [hy] with z hz
    have hu := mul_nonneg hz (sq_nonneg (m-L*(1+Y z)))
    rw [gate]
    field_simp
    linarith only [hu]
  have hu := integral_mono_ae (hi.const_mul (2*m*L)) ((hg.const_mul _).add ((hi.fun_add hj).const_mul _)) hh
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,integral_add (hg.const_mul _) ((hi.fun_add hj).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hi hj] at hu
  apply le_of_mul_le_mul_left _ hp
  unfold L m at hu
  linarith only [hu]

theorem dispersion {Y : Ω → ℝ} (hy : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hi : Integrable Y μ) (hj : Integrable (fun z => Y z^2) μ)
    (hg : Integrable (fun z => gate (Y z)) μ)
    (hp : 0 < ∫ z, gate (Y z) ∂μ) (hm : 0 < ∫ z, Y z ∂μ)
    (hd : (∫ z, Y z^2 ∂μ) ≤ c*(∫ z, Y z ∂μ)^2) :
    let m := ∫ z, Y z ∂μ
    let l := ∫ z, gate (Y z) ∂μ
    m/l ≤ 1+c*m ∧ (∫ z, Y z*gate (Y z)^2 ∂μ)/m ≤ 2*c*l := by
  intro m l
  have h₀ : m^2 ≤ l*(m+c*m^2) := (conditional_cauchy hy hi hj hg hp).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hp.le)
  have he : m ≤ l*(1+c*m) := by
    apply le_of_mul_le_mul_left _ (show 0 < m from hm)
    linarith
  refine ⟨(div_le_iff₀ hp).mpr (by rw [mul_comm]; exact he),?_⟩
  let F := fun z => Y z*gate (Y z)^2
  have h₁ : ∀ᵐ z ∂μ, 0 ≤ F z ∧ F z ≤ Y z ∧ F z ≤ Y z^2 := by
    filter_upwards [hy] with z hz
    have hh := gate_range hz
    have hu := mul_le_of_le_one_left hh.1 hh.2
    rw [← pow_two] at hu
    refine ⟨mul_nonneg hz (sq_nonneg _),mul_le_of_le_one_right hz (hu.trans hh.2),?_⟩
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hu.trans (gate_le hz)) hz
  have hf : Integrable F μ := hi.mono' (by
    exact hi.aestronglyMeasurable.mul (hg.aestronglyMeasurable.pow 2)) (h₁.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2.1)
  have hu : (∫ z, F z ∂μ)/m ≤ 1 :=
    (div_le_one hm).mpr (integral_mono_ae hf hi (h₁.mono fun _ h => h.2.1))
  have hv : (∫ z, F z ∂μ)/m ≤ c*m := by
    rw [div_le_iff₀ hm,mul_assoc,← pow_two]
    exact (integral_mono_ae hf hj (h₁.mono fun _ h => h.2.2)).trans hd
  have hl : 0 < l := hp
  have hc : 0 ≤ c := by
    by_contra! h
    exact (mul_neg_of_neg_of_pos h (pow_pos hm 2)).not_ge
      ((integral_nonneg (fun z => sq_nonneg (Y z))).trans hd)
  rcases le_total (c*l) (1/2) with h|h
  · apply hv.trans
    have h' : m ≤ 2*l := by nlinarith [show 0 < m from hm]
    linarith only [mul_le_mul_of_nonneg_left h' hc]
  exact hu.trans (by linarith)

end Dynamic

end
end LSV.Calibration.CIR
