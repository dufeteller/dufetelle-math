/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StripWindow

/-!
# Balancing endpoint error and integrated squared slope in the price band
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Strip
variable (S : Strip D)


def line (G : ℝ × ℝ → ℝ) (t x z : ℝ) :=
  ∫ u in uIcc x z, G (t,u)

theorem line_nonneg {G : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ G z) (t x z : ℝ) :
    0 ≤ line G t x z := integral_nonneg fun _ => hg _

theorem line_le_window {G : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ G z)
    {t x z r : ℝ} (hi : Integrable (fun u => G (t,u)) S.space)
    (hx : x ∈ Icc (-S.K) S.K) (hz : z ∈ Icc (-S.K) S.K) (hr : |x-z| ≤ r) :
    line G t x z ≤ S.window r G (t,x) := by
  let A := {u | |x-u| ≤ r}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have he : S.window r G (t,x) = ∫ u in A, G (t,u) ∂S.space := by
    rw [← integral_indicator hm]
    rfl
  have hs : uIcc x z ⊆ A ∩ Icc (-S.K) S.K := by
    intro u hu
    refine ⟨?_,uIcc_subset_Icc hx hz hu⟩
    change |x-u| ≤ r
    rw [abs_le] at hr ⊢
    rcases (mem_uIcc.mp hu) with h|h <;> constructor <;> linarith
  rw [he,space,Measure.restrict_restrict hm]
  change IntegrableOn (fun u => G (t,u)) (Icc (-S.K) S.K) at hi
  exact setIntegral_mono_set (hi.mono_set inter_subset_right) (ae_of_all _ fun _ => hg _)
    (ae_of_all _ hs)

theorem balance_width {U V A η : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ V) (hη : 0 < η)
    (hu : U*(1+V) ≤ (η/(1+A))^2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ U + A*ε^2*V ≤ η*ε := by
  let r := η/(1+A)
  let ε := r/(1+V)
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε*(1+V) = r := div_mul_cancel₀ _ (by positivity)
  have hrq : r*(1+A) = η := div_mul_cancel₀ _ (by positivity)
  have hu' : U ≤ r*ε := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+V)
    rw [mul_assoc,heq,← sq]
    exact hu
  refine ⟨ε,he,by nlinarith [mul_nonneg he.le hv,mul_nonneg hr.le ha],?_⟩
  have hv' : ε*V ≤ r := by nlinarith
  calc
    _ ≤ r*ε+A*ε*r := add_le_add hu' (by
      rw [show A*ε^2*V = A*ε*(ε*V) by ring]
      exact mul_le_mul_of_nonneg_left hv' (by positivity))
    _ = η*ε := by rw [← hrq]; ring

end Strip

end
end LSV.Calibration.CIR
