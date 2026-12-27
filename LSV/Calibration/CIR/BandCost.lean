/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BandTest

/-!
# A local time criterion requiring only a sequence of band widths
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace BandTest


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [MeasurableSpace E] {ν : Measure E}

def Small (ν : Measure E) (D Q : E → ℝ) : Prop :=
  ∀ η > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ g : E → ℝ, Integrable g ν ∧
    (∫ z, g z ∂ν) ≤ η*ε ∧ ∀ᵐ z ∂ν, 0 ≤ g z ∧ 0 ≤ Q z ∧ (|D z| ≤ ε → Q z ≤ g z)

theorem convergence {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hl : Tendsto ε atTop (𝓝 0))
    {X : Ω → ℝ} (hi : Integrable X μ) :
    Tendsto (fun n => ∫ o, test (ε n) (X o) ∂μ) atTop (𝓝 (∫ o, |X o| ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun o => |X o|)
    (fun n => (smooth _).continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable) hi.abs
    (fun n => ae_of_all _ fun o => by rw [Real.norm_eq_abs]; exact size (he n) _)
  apply ae_of_all
  intro o
  by_cases h : X o = 0
  · simp [h,test,shape]
  exact tendsto_const_nhds.congr' ((hl.eventually (gt_mem_nhds (abs_pos.mpr h))).mono
    fun n hn => (outside (he n) hn).symm)

theorem upper {D Q : E → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ ε > 0, ∀ x : ℝ,
      |deriv (deriv (test ε)) x| ≤ if |x| ≤ ε then C/ε else 0)
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η)
    {g : E → ℝ} (hi : Integrable g ν) (hg : (∫ z, g z ∂ν) ≤ η*ε)
    (h : ∀ᵐ z ∂ν, 0 ≤ g z ∧ 0 ≤ Q z ∧ (|D z| ≤ ε → Q z ≤ g z)) :
    (∫ z, deriv (deriv (test ε)) (D z)*Q z ∂ν) ≤ C*η := by
  by_cases hj : Integrable (fun z => deriv (deriv (test ε)) (D z)*Q z) ν
  · refine le_trans (b := ∫ z, C/ε*g z ∂ν) (integral_mono_ae hj (hi.const_mul _) ?_) ?_
    · filter_upwards [h] with z hz
      have ha := (le_abs_self _).trans (hb ε he (D z))
      split_ifs at ha with hx
      · exact mul_le_mul ha (hz.2.2 hx) hz.2.1 (by positivity)
      exact (mul_nonpos_of_nonpos_of_nonneg ha hz.2.1).trans
        (mul_nonneg (by positivity) hz.1)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ C/ε)).trans_eq (by field_simp)
  rw [integral_undef hj]
  positivity

theorem contraction {D Q : E → ℝ} (h : Small ν D Q)
    {X Y : Ω → ℝ} (hx : Integrable X μ) (hy : Integrable Y μ)
    (hito : ∀ ε > 0, (∫ o, test ε (X o) ∂μ) - (∫ o, test ε (Y o) ∂μ) =
      (∫ z, deriv (deriv (test ε)) (D z)*Q z ∂ν)/2) :
    (∫ o, |X o| ∂μ) ≤ ∫ o, |Y o| ∂μ := by
  let η (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n) : 0 < η n := by unfold η; positivity
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε he hl g hi hg hh using fun n => h (η n) (hp n)
  have hlim := squeeze_zero (fun n => (he n).le) hl ht
  obtain ⟨C,hC,hb⟩ := bound
  have hb' (n) : (∫ o, test (ε n) (X o) ∂μ) - (∫ o, test (ε n) (Y o) ∂μ) ≤ C*η n/2 := by
    rw [hito _ (he n)]
    exact div_le_div_of_nonneg_right (upper hC hb (he n) (hp n) (hi n) (hg n) (hh n))
      (by norm_num)
  have hh' := le_of_tendsto_of_tendsto' ((convergence he hlim hx).sub (convergence he hlim hy))
    ((ht.const_mul C).div_const 2) hb'
  simpa only [mul_zero,zero_div,sub_nonpos] using hh'

end BandTest

end
end LSV.Calibration.CIR
