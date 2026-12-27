/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicMass

/-!
# Derivative in price of the projected masses on each time section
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


variable (b : Multiplier)

theorem data_rows :
    ∀ᵐ z ∂(D.model P).base, U.h.Fibre z ∧ Integrable (fun y => U.charge (z,y)) ray :=
  U.h.fibres.and (U.charge_rows .price)

theorem slope_bound :
    ∀ᵐ z ∂U.law, U.dS b z ^ 2 ≤ U.S b z * (b.B*U.X z) :=
  U.F.paid_ac.ae_le (U.F.prices_ac.ae_le (U.data_rows.mono fun _ hz =>
    (U.differential_row b hz.1 hz.2).2.1))

theorem scaled_square {f g : ℝ → ℝ} (h : SectionDerivative univ f g) (c : ℝ) :
    SectionDerivative univ (fun x => c * f x ^ 2) (fun x => c * (2*f x*g x)) := by
  have hw : SectionDerivative univ (fun _ => c) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  refine (hw.mul (h.mul h)).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;> ring

set_option maxHeartbeats 130000 in
theorem section_derivative : ∀ᵐ t ∂Fisher.times D.T,
    SectionDerivative univ (fun x => U.S b (t,x)) (fun x => U.dS b (t,x)) := by
  have hh := U.data_rows
  rw [Sequence.base_plane] at hh
  filter_upwards [U.lines,U.local_cost .price,Measure.ae_ae_of_ae_prod (μ := Fisher.times D.T) (ν := volume) hh] with t ht hc he
  let l (v : ℝ × ℝ) : Cylinder := ((t,v.1),v.2)
  have hl : Measurable l := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  refine Projection.derivative (f := U.density b ∘ l) (g := U.differential b ∘ l)
    (Projection.localized ((U.density_meas b).comp hl)
      (continuous_const (y := b.B)).locallyIntegrable
      (he.mono fun x hz => U.density_row (z := (t,x)) b hz.1)) ?_ ?_
  · have hj : LocallyIntegrable (fun x => b.B*(1+U.X (t,x))) volume :=
      ((continuous_const (y := (1:ℝ))).locallyIntegrable.add hc).continuous_mul continuous_const
    refine Projection.localized ((U.differential_meas b).comp hl) hj ?_
    filter_upwards [he] with x hx
    have hu := U.differential_row (z := (t,x)) b hx.1 hx.2
    exact ⟨hu.1,hu.2.2⟩
  filter_upwards [ht] with y hy
  exact scaled_square hy (b.w y)

def first : Multiplier where
  w y := (1+y)⁻¹
  B := 1
  meas := by fun_prop
  pos := one_pos
  bound y hy := ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩

theorem first_eq (hz : U.h.Fibre z) : U.S first z = U.ℒ z / U.M z := by
  rw [U.ℒ_eq hz]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [density,first,div_eq_inv_mul]

theorem first_bounds (hz : U.h.Fibre z) : U.S first z ∈ Ioc 0 1 := by
  refine ⟨by rw [U.first_eq hz]; exact div_pos (U.ℒ_bounds hz).1 (Physical.mean_pos _ _),?_⟩
  exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans (U.density_row first hz).2)

end Quadratic.Construction
end
end LSV.Calibration.CIR
