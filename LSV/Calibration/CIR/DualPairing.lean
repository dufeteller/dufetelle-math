/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualBoundary

/-!
# Integration by parts in price with no joint measurability assumption on the derivative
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

theorem price_int (hf : Bdd f) (t : ℝ) : IntegrableOn (fun x => f (t,x)) half := by
  have : IsFiniteMeasure (volume.restrict half) := by unfold half; infer_instance
  exact hf.integrable (p := fun x => (t,x)) (by fun_prop)

theorem pairing (h : Regular m M L U A) (hl : L ≤ 1) (H : Profile (base A) V F) :
    (∫ z in domain, slope U z*F z) ≤ ∫ z in domain, bound M L U V A F z := by
  have hi := bounded_add ((slope_bdd U).mul H.bounded) (balance_bdd U V)
  have hj := bound_bdd M L U V h.measurable H.bounded
  rw [← H.pair_time U]
  apply price_mono (on_compact hi domain_compact) (on_compact hj domain_compact)
  intro t ht
  let K : ℝ≥0 := ⟨L,h.lip_nonneg⟩
  have hm : LipschitzOnWith K (fun x => A (back t,x)) half := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact h.lip _ (date_in (back_mem ht)) _ (half_space hx) _ (half_space hy)
  obtain ⟨b,hb,he⟩ := hm.extend_real
  have hab : AbsolutelyContinuousOnInterval b 0 (1/4) :=
    hb.lipschitzOnWith.absolutelyContinuousOnInterval
  have ha := ac_surface U V t hab
  have hn : (0:ℝ) ≤ 1/4 := by norm_num
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp ha.intervalIntegrable_deriv
  have hz : (∫ x in half, deriv (surface U V b t) x) = 0 := by
    rw [half,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hn,
      ha.integral_deriv_eq_sub]
    rw [surface,surface,H.zero,H.edge]
    ring
  have hx := integral_add (price_int hj t) hd
  rw [hz,add_zero] at hx
  rw [← hx]
  apply integral_mono_ae (price_int hi t) ((price_int hj t).fun_add hd)
  filter_upwards [ae_restrict_mem (show MeasurableSet half from measurableSet_Icc),
    ae_restrict_of_ae hab.ae_differentiableAt] with x hx hd'
  have dh := (hd' (by rw [uIcc_of_le hn]; exact hx)).hasDerivAt
  have hc := dh.le_of_lipschitz hb
  rw [Real.norm_eq_abs] at hc
  exact surface_cost h hl H ht hx (he hx).symm dh hc

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
