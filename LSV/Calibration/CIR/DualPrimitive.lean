/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualPower

/-!
# Time calculus for the adjoint solution on its active interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


structure Primitive (u v : Line) : Prop where
  ac : AbsolutelyContinuousOnInterval u (-(1/16)) 0
  deriv : ∀ᵐ s ∂volume.restrict dates, HasDerivAt u (v s) s

theorem primitive (hi : IntervalIntegrable v volume (-(1/16)) 0)
    (h : ∀ s ∈ dates, w s = w (-(1/16)) + ∫ u in (-(1/16))..s, v u) :
    Primitive w v := by
  let W (s : ℝ) := w (-(1/16)) + ∫ u in (-(1/16))..s, v u
  have hc : ContDiff ℝ 1 (fun _ : ℝ => w (-(1/16))) := contDiff_const
  have ha : AbsolutelyContinuousOnInterval W (-(1/16)) 0 :=
    hc.contDiffOn.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have he : uIcc (-(1/16:ℝ)) 0 = dates := uIcc_of_le (by norm_num)
  refine ⟨ha.congr (fun s hs => (h s (he ▸ hs)).symm),?_⟩
  have ht : ∀ᵐ s ∂volume.restrict dates, s ∈ Ioo (-(1/16:ℝ)) 0 := by
    rw [dates,time,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht,ae_restrict_of_ae hi.ae_hasDerivAt_integral] with s hs hh
  have hu : s ∈ uIcc (-(1/16:ℝ)) 0 := he.symm ▸ (Ioo_subset_Icc_self hs : s ∈ dates)
  have hd : HasDerivAt W (v s) s := (hh hu _ left_mem_uIcc).const_add _
  exact hd.congr_of_eventuallyEq ((eventually_mem_nhds_iff.mpr (isOpen_Ioo.mem_nhds hs)).mono fun u hu =>
    h _ (Ioo_subset_Icc_self (mem_of_mem_nhds hu)))

theorem time_primitive (U : Flow) (x : ℝ) :
    Primitive (fun t => U.u (t,x)) (fun t => U.p (t,x)) := by
  refine primitive (U.bp.vertical x _ _) fun t ht => ?_
  have hi : t ∈ time 1 := ⟨by linarith [ht.1],ht.2⟩
  rw [← U.dt _ (by norm_num [time] : -(1/16:ℝ) ∈ time 1) _ hi x]
  ring

theorem Primitive.integral (h : Primitive w v) :
    (∫ s in dates, v s) = w 0 - w (-(1/16)) := by
  have hh : v =ᵐ[volume.restrict dates] _root_.deriv w := h.deriv.mono fun _ hz => hz.deriv.symm
  rw [integral_congr_ae hh,dates,time,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/16:ℝ) ≤ 0),h.ac.integral_deriv_eq_sub]

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
