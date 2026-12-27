/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSeparation
import LSV.Calibration.CIR.SmoothDifference
import LSV.Calibration.CIR.FibreProfile

/-!
# Vertical compensation for the physical conditional laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)


open Sequence.Limit (cover_panel innerRad outerRad)

theorem exhaust {R : ℝ × ℝ → Prop} (h : ∀ S : Strip D, ∀ᵐ z ∂S.area, R z) :
    ∀ᵐ z ∂(D.model P).base, R z := by
  have hh (n : ℕ) : ∀ᵐ z ∂(D.model P).base, innerRad n < D.T →
      z ∈ Axis.factor.panel D (innerRad n) (outerRad n) → R z := by
    by_cases hn : innerRad n < D.T
    · let S : Strip D := ⟨innerRad n,by unfold innerRad; positivity,hn,
        outerRad n,by unfold outerRad; positivity⟩
      have ha := h S
      rw [← S.restrict_base P,ae_restrict_iff' S.borel] at ha
      exact ha.mono fun _ hz _ => hz
    exact ae_of_all _ fun _ he => (hn he).elim
  have ht : ∀ᶠ n in atTop, innerRad n < D.T :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds D.pos)
  filter_upwards [ae_all_iff.2 hh,cover_panel .factor D P] with z hz ht'
  obtain ⟨j,hj,hj'⟩ := (ht.and ht').exists
  exact hz j hj hj'

theorem profiles : ∀ᵐ z ∂(D.model P).base, ∃ Q : Profile P.ν,
    Q.u =ᵐ[ray] (fun y => U.h.conditional (z,y)) ∧ Q.M = U.M z ∧ Q.I = U.I z := by
  apply exhaust
  intro S
  filter_upwards [(U.energy_strip .factor).profiles S] with z hz
  obtain ⟨Q,hq,hm,hi⟩ := hz
  refine ⟨Q,hq,hm,hi.trans ?_⟩
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [expense,Axis.cost,Mode.w,one_mul]

def layer (z : ℝ × ℝ) := ∫ y, θ P.ν n y * U.h.conditional (z,y) ∂ray
def nearZero (z : ℝ × ℝ) := ∫ y, (window n).indicator (fun v => U.h.conditional (z,v)) y ∂ray

theorem layer_zero : U.layer 0 = U.ℒ := rfl

theorem layer_meas : Measurable (U.layer n) :=
  (((SmoothCut.meas P.ν n).comp measurable_snd).mul
    U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem nearZero_meas : Measurable (U.nearZero n) := by
  have hm := U.h.conditional_measurable.indicator (measurable_snd (SmoothCut.window_meas n))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem profile_values : ∀ᵐ z ∂(D.model P).base, ∃ Q : Profile P.ν,
    Q.M = U.M z ∧ Q.I = U.I z ∧ (∀ j, SmoothCut.L Q j = U.layer j z) ∧
    ∀ j, SmoothCut.U Q j = U.nearZero j z := by
  filter_upwards [U.profiles] with z hz
  obtain ⟨Q,hq,hm,hi⟩ := hz
  refine ⟨Q,hm,hi,fun j => integral_congr_ae ?_,fun j => integral_congr_ae ?_⟩
  · filter_upwards [hq] with y hy
    exact congrArg (θ P.ν j y * ·) hy
  filter_upwards [hq] with y hy
  by_cases h : y ∈ window j <;> simp [h,hy]

theorem estimate_four : ∀ᵐ z ∂U.law,
    |U.layer (n+1) z-U.layer n z| ≤
      2*√(C P.ν^2+2/P.ν^2)*√(radius n*(1+U.I z)*U.nearZero n z) ∧
    |U.layer (n+1) z-U.layer n z| ≤ 36*C P.ν*U.nearZero n z*U.layer n z := by
  apply U.F.paid_ac.ae_le
  apply U.F.prices_ac.ae_le
  filter_upwards [U.profile_values] with z hz
  obtain ⟨Q,_,hi,he,hv⟩ := hz
  rw [← he,← he,← hv,← hi]
  exact SmoothCut.estimate_four Q n

end Quadratic.Construction
end
end LSV.Calibration.CIR
