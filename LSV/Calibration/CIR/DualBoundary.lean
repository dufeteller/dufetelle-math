/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualResidual

/-!
# The spatial boundary term for a Lipschitz diffusion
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

variable {V : Flow} {q : ℝ}

def surface (U V : Flow) (b : Line) (t x : ℝ) :=
  (-t)*(x*(1/4-x))*(U.u (back t,x)*V.v (t,x)-U.v (back t,x)*V.u (t,x)) +
  (-t)*(1/4-2*x)*b x*(U.u (back t,x)*V.u (t,x))

theorem smooth_line {u v : Line} (h : ∀ x, HasDerivAt u (v x) x) (hc : Continuous v) :
    AbsolutelyContinuousOnInterval u 0 (1/4) := by
  have he : deriv u = v := funext fun x => (h x).deriv
  have hh : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr
    ⟨fun x => (h x).differentiableAt,he.symm ▸ hc⟩
  exact hh.contDiffOn.absolutelyContinuousOnInterval

theorem ac_u (U : Flow) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => U.u (t,x)) 0 (1/4) :=
  smooth_line (U.dx t) (U.cg.comp (continuous_const.prodMk continuous_id))

theorem ac_v (U : Flow) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => U.v (t,x)) 0 (1/4) :=
  smooth_line (U.dv t) (U.cp t)

theorem ac_surface (U V : Flow) (t : ℝ)
    (hb : AbsolutelyContinuousOnInterval b 0 (1/4)) :
    AbsolutelyContinuousOnInterval (surface U V b t) 0 (1/4) := by
  have he : ContDiff ℝ 1 (fun x : ℝ => (-t)*(x*(1/4-x))) := by fun_prop
  have hd : ContDiff ℝ 1 (fun x : ℝ => (-t)*(1/4-2*x)) := by fun_prop
  exact (he.contDiffOn.absolutelyContinuousOnInterval.fun_mul
    (((ac_u U _).fun_mul (ac_v V _)).fun_sub ((ac_v U _).fun_mul (ac_u V _)))).fun_add
    ((hd.contDiffOn.absolutelyContinuousOnInterval.fun_mul hb).fun_mul
      ((ac_u U _).fun_mul (ac_u V _)))

theorem half_space (hx : x ∈ half) : x ∈ space 1 :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem surface_cost (h : Regular m M L U A) (hl : L ≤ 1) (H : Profile (base A) V F)
    (ht : t ∈ dates) (hx : x ∈ half) (he : b x = A (back t,x)) (hb : HasDerivAt b y x)
    (hy : |y| ≤ L) :
    slope U (t,x)*F (t,x) + balance U V (t,x) ≤
      bound M L U V A F (t,x) + deriv (surface U V b t) x := by
  have hu := date_in (back_mem ht)
  have hc := h.diffusion (back t,x) ⟨hu,half_space hx⟩
  have ha := base_in h t (date_in ht)
  have hj : |A (back t,x)-base A t| ≤ L := by
    rw [base_eq _ ht]
    have hi := h.lip _ hu x (half_space hx) 0 (by norm_num [space])
    rw [sub_zero,abs_of_nonneg hx.1] at hi
    exact hi.trans (mul_le_of_le_one_right h.lip_nonneg (by linarith [hx.2]))
  have hd : HasDerivAt (fun x : ℝ => (-t)*(x*(1/4-x))) ((-t)*(1/4-2*x)) x := by
    convert ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub (1/4))).const_mul (-t) using 1
    ring
  have hw : HasDerivAt (fun x : ℝ => (-t)*(1/4-2*x)) ((-t)*(-2)) x := by
    convert (((hasDerivAt_id' x).const_mul 2).const_sub (1/4)).const_mul (-t) using 1
    ring
  have hh := (hd.fun_mul (((U.dx (back t) x).fun_mul (V.dv t x)).fun_sub
    ((U.dv (back t) x).fun_mul (V.dx t x)))).fun_add ((hw.fun_mul hb).fun_mul
      ((U.dx (back t) x).fun_mul (V.dx t x)))
  have ht' : |-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hd' : |1/4-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hw' : |x*(1/4-x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
    nlinarith [hx.2,sq_nonneg x]
  have hi := residual ht' hw' hd'
    ((abs_of_pos (h.positive.trans_le hc.1)).le.trans hc.2)
    ((abs_of_pos (h.positive.trans_le ha.1)).le.trans ha.2) (hy.trans hl) hj
    (U.u (back t,x)) (U.g (back t,x)) (U.error A (back t,x)) (V.u (t,x)) (V.g (t,x)) (F (t,x))
  rw [← sub_le_iff_le_add,show deriv (surface U V b t) x = _ from hh.deriv]
  unfold bound data balance slope rev
  rw [cut_eq ht hx,edge_eq _ hx,he,H.flux t (date_in ht)]
  refine le_trans (le_of_eq ?_) hi
  simp only [Flow.error]
  ring

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
