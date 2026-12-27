/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDivergence

/-!
# The spatial energy estimate for the actual transformed characteristics
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}

open ProbabilityTheory
variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


theorem spatial (Q : Kernel ℝ Cell) [IsMarkovKernel Q] (K : ℝ) :
    ∃ L, ∀ n t, Day J Q K t →
      (∫ z, avg Q (W.U n) (t,z)*avg Q (W.rate J n) (t,z) ∂region R) +
        gap D*(∫ z, avg Q (W.A n) (t,z)*avg Q (W.V J n) (t,z) ∂region R) ≤
          priceCost R (gap D) L := by
  obtain ⟨L,hL⟩ := W.line J Q K
  refine ⟨L,fun n t h => ?_⟩
  have he (X : ℝ) (hx : X = -R ∨ X = R) (Y : ℝ) : avg Q (W.V J n) (t,X,Y) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun b => W.traceV J n (t,b) hx Y)
  refine coercive (U := fun z => avg Q (W.U n) (t,z)) (V := fun z => avg Q (W.V J n) (t,z))
    (A := fun z => avg Q (W.A n) (t,z)) (X := fun z => avg Q (W.VX J n) (t,z))
    (W := fun z => avg Q (W.rate J n) (t,z)) W.rad
    ((W.dU J n).avg_cont h.int) ((W.dV J n).avg_cont h.int) ((W.dA J n).avg_cont h.int)
    ((W.dVX J n).avg_cont h.int) ((W.drate J n).avg_cont h.int) ?_
    (fun X Y => (W.dV J n).diff (W.dVX J n) h.int (fun x => (x,Y))
      (fun b x => W.diffV J n (t,b) x Y) X)
    (he _ (.inl rfl)) (he _ (.inr rfl)) (hL n t h)
  intro X Y
  have hd := (W.dU J n).diff (W.dA J n).neg h.int (fun x => (x,Y))
    (fun b x => W.diffX n (t,b) x Y) X
  simpa only [avg,integral_neg] using hd

theorem ac (h : ∀ᵐ t ∂times D.T, Day J Q K t)
    (reg : ∀ n z, AbsolutelyContinuousOnInterval (fun t => avg Q (W.U n) (t,z)) 0 D.T)
    (ht : ∀ n z, ∀ᵐ t ∂times D.T,
      avg Q (W.rate J n) (t,z) = 2*deriv (fun s => avg Q (W.U n) (s,z)) t) :
    target D.T Q (W.mass J) (view P) ≪ (volume : Measure Point) := by
  obtain ⟨L,hL⟩ := W.spatial J Q K
  have hc : Control D.T K Q J.m := h.mono fun _ hh => ⟨hh.int,hh.budget⟩
  have hw : Integrable (W.mass J) (law D.T Q) := by
    have hm : Measurable (W.mass J) := (W.dmass J).meas.comp
      (measurable_id.prodMk (measurable_const (a := (0 : Cell))))
    rw [law,Measure.integrable_compProd_iff hm.aestronglyMeasurable]
    obtain ⟨A,ha,hA⟩ := (W.dmass J).bound
    refine ⟨h.mono fun t hd => (W.dmass J).int hd.int 0,
      (integrable_const (A*K)).mono' ?_ ?_⟩
    · exact (hm.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := Q)).aestronglyMeasurable
    filter_upwards [h] with t hd
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd.budget ha)
    rw [← integral_const_mul]
    exact integral_mono ((W.dmass J).int hd.int 0).norm (hd.int.const_mul _)
      (fun b => hA (t,b) 0)
  have he : ∀ᵐ p ∂law D.T Q, J.good p := by
    have hm : MeasurableSet {p | J.good p} := by
      have := J.measurable
      unfold Dynamics.good
      measurability
    exact (Measure.ae_compProd_iff hm).mpr (h.mono fun t hd => hd.good)
  refine estimate_ac (R := R) (K := L) D.pos (gap_pos D) hw
    (he.mono fun p hp => mul_nonneg (mul_nonneg hp.1.1.le (W.weight_range _).1) (sqrt_nonneg _))
    (FirstMoment.Young.view_cont P).measurable
    (ae_of_all _ fun p hp => W.weight_inside (right_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    (fun n => ⟨avg Q (W.U n),avg Q (W.rate J n),avg Q (W.A n),avg Q (W.V J n),
      fun z => ?_,reg n,ht n,(W.ddensity J n).avg_int hc,
      (W.dU J n).pair_int (W.drate J n) hc,(W.dA J n).pair_int (W.dV J n) hc,?_,
      h.mono fun t hd => hL n t hd⟩)
  · simp [avg,U,base]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    exact W.compare_avg J n hp p.2

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
