/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicProjection

/-!
# Sections of the selected gradients and their costs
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


abbrev root := U.h.root .price
abbrev slope := U.energy.G .price
abbrev charge := expense .price P .plain U.slope

theorem charge_eq (z : Cylinder) : U.charge z = 4*U.slope z^2 := by
  simp only [charge,expense,Axis.cost,Mode.w,mul_one]

theorem charge_rows (i : Axis) : ∀ᵐ z ∂(D.model P).base,
    Integrable (fun y => expense i P .plain (U.energy.G i) (z,y)) ray := by
  filter_upwards [(U.energy.finite i).prod_right_ae,U.h.fibres,Sequence.Limit.dates D P] with z hz hf ht
  have hp := mul_pos (pow_pos ht.1 U.F.m) hf.positive
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') _).mp
  refine hz.congr (ae_of_all _ fun y => ?_)
  dsimp only [expense,Axis.weight]
  ring

theorem energy_strip (i : Axis) : U.h.Energy i .plain (U.energy.G i) :=
  ⟨U.energy.weak i,Axis.strip (U.energy.finite i)⟩

theorem lines : ∀ᵐ t ∂Fisher.times D.T, ∀ᵐ y ∂ray,
    SectionDerivative univ (fun x => U.root ((t,x),y)) (fun x => U.slope ((t,x),y)) := by
  have h := U.energy_strip .price
  have he : Fisher.times D.T = (D.model P).clock := Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [he]
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := (D.model P).clock) (ν := ray) h.lines,
    Measure.ae_ae_of_ae_prod (μ := (D.model P).clock) (ν := ray) h.sections] with t ht ht'
  filter_upwards [ht,ht'] with y hy hy'
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨Line.rep (fun x => U.root ((t,x),y)) (fun x => U.slope ((t,x),y)),
    hy'.mono (fun _ hx => hx.1.symm),fun a b => ?_,hy'.mono (fun _ hx => hx.2)⟩
  rcases le_total a b with hab|hab
  · exact (hy a (mem_univ _) b (mem_univ _) hab).ac
  exact (hy b (mem_univ _) a (mem_univ _) hab).ac.mono (by rw [uIcc_comm])

theorem local_paid {f : Field} (hf : Integrable f U.law) :
    ∀ᵐ t ∂Fisher.times D.T, LocallyIntegrable (fun x => f (t,x)) volume := by
  have hi := (U.F.paid_transfer _).1.mp hf
  have hh := (Fisher.density_transfer U.F.q U.F.equation.1 _).1.mp hi
  filter_upwards [hh.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t ht hs
  have hp (x : ℝ) : 0 < U.F.q.q (t,x)*t^U.F.m :=
    mul_pos (U.F.q.positive _ hs _) (pow_pos hs.1 _)
  have hc : Continuous (fun x => (U.F.q.q (t,x)*t^U.F.m)⁻¹) :=
    ((U.F.q.continuous _ hs).mul continuous_const).inv₀ (fun x => (hp x).ne')
  refine (ht.locallyIntegrable.mul_continuous hc).congr (ae_of_all _ fun x => ?_)
  change U.F.q.q (t,x)*(t^U.F.m*f (t,x)) * (U.F.q.q (t,x)*t^U.F.m)⁻¹ = _
  rw [← mul_assoc,mul_right_comm,mul_inv_cancel₀ (hp x).ne',one_mul]

theorem local_cost (i : Axis) :
    ∀ᵐ t ∂Fisher.times D.T, LocallyIntegrable (fun x => U.energy.row i (t,x)) volume :=
  U.local_paid (U.energy.row_integral i).1

end Quadratic.Construction
end
end LSV.Calibration.CIR
