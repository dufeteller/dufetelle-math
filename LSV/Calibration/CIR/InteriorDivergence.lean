/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorComparison

/-!
# The vertical divergence identity gives a uniform bound along each price line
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


omit [IsMarkovKernel Q] in
theorem flux_eq (h : Day J Q K t) (z : Cell) :
    avg Q (W.flux J n) (t,z) = avg Q (W.UY n) (t,z) -
      2*(avg Q (W.G J n) (t,z) + avg Q (W.residual J n) (t,z)) := by
  dsimp only [avg,flux]
  have hi := (W.dG J n).int h.int z
  have hj := (W.dres J n).int h.int z
  rw [integral_sub ((W.dUY J n).int h.int z) ((hi.fun_add hj).const_mul _),
    integral_const_mul,integral_add hi hj]

omit [IsMarkovKernel Q] in
theorem rate_eq (h : Day J Q K t) (z : Cell) :
    avg Q (W.rate J n) (t,z) + avg Q (W.VX J n) (t,z) =
      avg Q (W.fluxY J n) (t,z) + avg Q (W.source J n) (t,z) := by
  dsimp only [avg,rate]
  have hi := (W.dfluxY J n).int h.int z
  have hj := (W.dsource J n).int h.int z
  rw [integral_sub (hi.fun_add hj) ((W.dVX J n).int h.int z),
    sub_add_cancel,integral_add hi hj]

theorem line (Q : Kernel ℝ Cell) [IsMarkovKernel Q] (K : ℝ) :
    ∃ L, ∀ n t, Day J Q K t → ∀ X,
      (∫ Y, avg Q (W.U n) (t,X,Y) *
        (avg Q (W.rate J n) (t,X,Y) + avg Q (W.VX J n) (t,X,Y)) ∂space R) ≤
        (1-gap D)*(∫ Y, avg Q (W.A n) (t,X,Y)*avg Q (W.V J n) (t,X,Y) ∂space R) +
          allowance R (gap D) L := by
  obtain ⟨C,hc,hC⟩ := W.residual_avg (Q := Q) J
  obtain ⟨L,hL⟩ := W.integrated (Q := Q) J K hc
  refine ⟨L,fun n t h X => ?_⟩
  have hr : Continuous (fun Y : ℝ => (X,Y)) := continuous_const.prodMk continuous_id
  have he (Y : ℝ) (hy : Y = -R ∨ Y = R) : avg Q (W.U n) (t,X,Y) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun b => W.traceU n (t,b) X hy)
  refine vertical (u := fun Y => avg Q (W.U n) (t,X,Y))
    (v := fun Y => avg Q (W.flux J n) (t,X,Y))
    (f := fun Y => avg Q (W.UY n) (t,X,Y))
    (g := fun Y => avg Q (W.fluxY J n) (t,X,Y))
    (p := fun Y => avg Q (W.A n) (t,X,Y)*avg Q (W.V J n) (t,X,Y))
    (w := fun Y => avg Q (W.rate J n) (t,X,Y) + avg Q (W.VX J n) (t,X,Y))
    (e := fun Y => avg Q (extra J n P C) (t,X,Y) + |avg Q (W.source J n) (t,X,Y)|)
    W.rad (gap_pos D)
    (((W.dU J n).avg_cont h.int).comp hr) (((W.dflux J n).avg_cont h.int).comp hr)
    (((W.dUY J n).avg_cont h.int).comp hr) (((W.dfluxY J n).avg_cont h.int).comp hr)
    ((((W.dA J n).avg_cont h.int).mul ((W.dV J n).avg_cont h.int)).comp hr)
    ((((W.drate J n).avg_cont h.int).add ((W.dVX J n).avg_cont h.int)).comp hr)
    ((((dextra J n P C).avg_cont h.int).add ((W.dsource J n).avg_cont h.int).abs).comp hr)
    ((W.dU J n).diff (W.dUY J n) h.int (fun y => (X,y)) (fun b => W.diffY n (t,b) X))
    ((W.dflux J n).diff (W.dfluxY J n) h.int (fun y => (X,y))
      (fun b => W.diffFlux J n (t,b) X))
    (he _ (.inl rfl)) (he _ (.inr rfl))
    (fun Y => add_nonneg (integral_nonneg (fun _ => extra_pos J n hc P _ _)) (abs_nonneg _))
    (hL n t h X) ?_
  intro Y
  rw [W.rate_eq J n h,W.flux_eq J n h]
  exact coupled (gap_pos D) ((sq_nonneg _).trans (W.compare_avg J n h (X,Y)))
    (W.mixed_avg J n h (X,Y)) (gap_le D) (hC n h (X,Y))
    (integral_nonneg_of_ae (h.good.mono fun _ hp => W.U_pos J n hp _))

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
