/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherTime

/-!
# Integrating the regularized information by parts over the whole price line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

variable {p X XX V Y : Field}


def divergence (p X XX V Y : Field) (ε : ℝ) (z : ℝ × ℝ) :=
  z.1^2 * (quotient p X ε z*Y z + correction p X XX ε z*V z)

def work (p X XX V : Field) (ε : ℝ) (z : ℝ × ℝ) :=
  z.1*(X z^2/(p z+ε)) + z.1^2*((-XX z*V z + X z^2/(p z+ε)*V z/2)/(p z+ε))

namespace Regular
variable (h : Regular T p X XX V Y) (he : 0 < ε)
include h he

theorem raw_integrable : Integrable (raw p X V Y ε) (plane T) := by
  have ha := bounded_product (h.coeff he) h.first
  have hb := bounded_product (h.coeff he) h.cross
  have hc := bounded_product (h.coeff he).sq h.velocity
  have hd := time_product ha 1
  simp only [pow_one] at hd
  exact hd.add (time_product (hb.sub (hc.div_const 2)) 2)

theorem divergence_zero :
    Integrable (divergence p X XX V Y ε) (plane T) ∧
    (∫ z, divergence p X XX V Y ε z ∂plane T) = 0 := by
  have ha := bounded_product (h.coeff he) h.cross
  have hb := bounded_product (h.shift he) h.velocity
  have hc := bounded_product (h.coeff he) h.velocity
  have hi : Integrable (divergence p X XX V Y ε) (plane T) := time_product (ha.add hb) 2
  refine ⟨hi,?_⟩
  rw [plane,integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [h.dy,ha.prod_right_ae,hb.prod_right_ae,hc.prod_right_ae] with t hy h₁ h₂ h₃
  have heq := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => h.derivative he t x) (fun x _ => hy x) h₁ h₂ h₃
  simp only [divergence,integral_const_mul,integral_add h₁ h₂,heq,neg_add_cancel,mul_zero,
    Pi.zero_apply]

theorem work_nonneg :
    Integrable (work p X XX V ε) (plane T) ∧ 0 ≤ ∫ z, work p X XX V ε z ∂plane T := by
  obtain ⟨hi,hz⟩ := h.divergence_zero he
  have hh : work p X XX V ε = fun z => raw p X V Y ε z - divergence p X XX V Y ε z := by
    funext z
    unfold work raw divergence correction quotient
    ring
  rw [hh,integral_sub (h.raw_integrable he) hi,hz,sub_zero,plane,
    integral_prod_symm _ (h.raw_integrable he)]
  exact ⟨(h.raw_integrable he).sub hi,integral_nonneg (h.time_boundary he)⟩

end Regular

end Fisher

end
end LSV.Calibration.CIR
