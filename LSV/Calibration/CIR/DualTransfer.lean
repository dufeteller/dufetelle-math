/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualPairing

/-!
# Transferring the high exponent estimate to the primal pairing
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

theorem young (h : p.HolderConjugate q) (x y : ℝ) :
    |x| * |y| ≤ |x|^p + |y|^q :=
  (Real.young_inequality_of_nonneg (abs_nonneg x) (abs_nonneg y) h).trans
    (add_le_add (div_le_self (by positivity) (holderConjugate_iff.mp h).1.le)
      (div_le_self (by positivity) (holderConjugate_iff.mp h.symm).1.le))

theorem majorant (h : p.HolderConjugate q) (hl : L ∈ Icc (0:ℝ) 1) (M : ℝ)
    (u g f z d : ℝ) :
    loss M*d*(|u|+|g|+|f|)+L*|z| * |g| ≤
      3*loss M*|d|^p + L*|z|^p + (loss M+1)*(|g|^q+|u|^q+|f|^q) := by
  have hc := (loss_pos M).le
  have he := mul_le_mul_of_nonneg_left (young h z g) hl.1
  have hj := mul_le_mul_of_nonneg_right hl.2 (by positivity : 0 ≤ |g|^q)
  have hi := mul_le_mul_of_nonneg_right (le_abs_self d)
    (by positivity : 0 ≤ |u|+|g|+|f|)
  have hh : d*(|u|+|g|+|f|) ≤ 3*|d|^p+(|g|^q+|u|^q+|f|^q) := by
    linarith only [hi,young h d u,young h d g,young h d f]
  linarith only [he,hj,mul_le_mul_of_nonneg_left hh hc,show 0 ≤ |u|^q+|f|^q by positivity]

theorem test_cost (h : p.HolderConjugate q) (H : Regular m M L U A) (hl : L ≤ 1)
    (hv : Profile (base A) V F) :
    (∫ z in domain, slope U z*F z) ≤
      3*loss M*moment domain (data U A) p + L*moment domain (slope U) p +
      (loss M+1)*(moment domain V.g q + moment domain V.u q + moment domain F q) := by
  have hp := h.pos.le
  have hq := h.symm.pos.le
  have hi := on_compact (power_bdd (rev_bdd (data_bdd U H.measurable)) hp) domain_compact
  have hz := on_compact (power_bdd (slope_bdd U) hp) domain_compact
  have hg := on_compact (power_bdd V.bg hq) domain_compact
  have hu := on_compact (power_bdd V.bu hq) domain_compact
  have hf := on_compact (power_bdd hv.bounded hq) domain_compact
  have hd := (hi.const_mul (3*loss M)).fun_add (hz.const_mul L)
  have he := ((hg.fun_add hu).fun_add hf).const_mul (loss M+1)
  have hb := on_compact (bound_bdd M L U V H.measurable hv.bounded) domain_compact
  have hh := integral_mono hb (hd.fun_add he) (fun z =>
    majorant h ⟨H.lip_nonneg,hl⟩ M (V.u z) (V.g z) (F z) (slope U z) (rev (data U A) z))
  rw [integral_add hd he,integral_add (hi.const_mul _) (hz.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add (hg.fun_add hu) hf,
    integral_add hg hu] at hh
  rw [← rev_norm (data_bdd U H.measurable) hp]
  exact (pairing H hl hv).trans hh

theorem transfer (hm : 0 < m) (M : ℝ) (h : p.HolderConjugate q) (hq : 2 < q) :
    ∃ B > (0:ℝ), ∀ {L U A V F}, Regular m M L U A → L ≤ 1 → Profile (base A) V F →
      (∫ z in domain, slope U z*F z) ≤
      3*loss M*moment domain (data U A) p + L*moment domain (slope U) p +
      B*moment domain F q := by
  obtain ⟨C,hC,hc⟩ := bounded_profile hm M hq
  have he := loss_pos M
  refine ⟨(loss M+1)*(C+1),by positivity,?_⟩
  intro L U A V F H hl hv
  have hi := hc (base_bdd H.measurable) (base_in H) hv
  refine (test_cost h H hl hv).trans (add_le_add le_rfl ?_)
  rw [mul_assoc (loss M+1),add_mul C,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity)

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
