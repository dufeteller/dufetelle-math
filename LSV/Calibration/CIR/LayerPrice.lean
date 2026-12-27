/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerPairing

/-!
# The price term with the true conditional mean and the canonical flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B : ℝ}

variable {m : ℝ}


def mean (U : Pt → ℝ → ℝ) (z : Pt) := ∫ y, U z y*y ∂ray

def priceTerm (a q : Field) (U : Pt → ℝ → ℝ) (m : ℝ) :=
  -(1/2:ℝ) * ∫ t in Icc (0:ℝ) 1, t^m * ∫ x,
    flux a q (t,x) * deriv (fun z => log (mean U (t,z))) x

namespace Frequency
variable (F : Frequency)

def sectionLaw (ν r : ℝ) (z : Pt) := Layer.law ν (F.width r) (F.signal ν r z)

theorem mean_eq (hν : ν ∈ Ioo (0:ℝ) 1) (hr : Fine r) (z : Pt) :
    mean (F.sectionLaw ν r) z = ν * exp (-F.signal ν r z) :=
  (Layer.barycentre hν (F.width_small hr) _).2

theorem log_deriv (hν : ν ∈ Ioo (0:ℝ) 1) (hr : Fine r) (t x : ℝ) :
    HasDerivAt (fun z => log (mean (F.sectionLaw ν r) (t,z)))
      (-(Layer.size ν (F.width r) * grad (F.probe r) (t,x))) x := by
  simp only [F.mean_eq hν hr,log_mul hν.1.ne' (exp_pos _).ne',log_exp]
  exact (F.signal_deriv hr ν t x).neg.const_add _

theorem flux_integral (ha : Admissible F.mass F.velocity 0 a) (hb : F.b = 0)
    (hr : Fine r) (ht : t ∈ slab r) :
    (∫ x, flux (coefficient F.mass F.velocity a) (density F.mass a) (t,x) *
      grad (F.probe r) (t,x)) = F.total a r t := by
  have he : ContinuousOn (fun x => F.oscillation (t,x)*grad (F.probe r) (t,x)) prices :=
    ((F.osc_cont hr).mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have hg : ContinuousOn (fun x => grad background (t,x)*F.probe r (t,x)) prices :=
    (background_grad.mul (F.probe_smooth hr.1).continuous.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨slab_time hr ht,hx⟩)
  have hf : ContinuousOn (fun x => background (t,x)*grad (F.probe r) (t,x)) prices :=
    (background_cont.mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨slab_time hr ht,hx⟩)
  have hi := he.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hj := hg.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hu := hf.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := prices) (fun x hx =>
    by rw [F.grad_zero hr.1 (fun h => hx h.2),mul_zero]),total]
  unfold paired
  rw [integral_sub (hi.const_mul _) hj,sub_eq_add_neg,← F.background_parts hr (slab_time hr ht),
    ← integral_add (hi.const_mul _) hu]
  apply integral_congr_ae
  rw [prices,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [F.flux_eq ha hb hr ht (abs_lt.mpr hx)]
  ring

theorem term_eq (ha : Admissible F.mass F.velocity 0 a) (hb : F.b = 0)
    (hν : ν ∈ Ioo (0:ℝ) 1) (hr : Fine r) (m : ℝ) :
    priceTerm (coefficient F.mass F.velocity a) (density F.mass a) (F.sectionLaw ν r) m =
      Layer.size ν (F.width r)/2 * ∫ t in slab r, t^m*F.total a r t := by
  let G := flux (coefficient F.mass F.velocity a) (density F.mass a)
  have he (t : ℝ) : (∫ x, G (t,x)*deriv (fun z => log (mean (F.sectionLaw ν r) (t,z))) x) =
      -(Layer.size ν (F.width r)) * ∫ x, G (t,x)*grad (F.probe r) (t,x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [(F.log_deriv hν hr t x).deriv]
    ring
  let H := fun t => t^m * ∫ x, G (t,x)*grad (F.probe r) (t,x)
  have hz (t : ℝ) (ht : t ∉ slab r) : H t = 0 := by
    have hu (x : ℝ) := F.grad_zero (x := x) (t := t) hr.1 (fun h => ht h.1)
    simp [H,hu]
  have hs : slab r ⊆ Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [(slab_time hr ht).1],by linarith [(slab_time hr ht).2]⟩
  have hi : (∫ t in Icc (0:ℝ) 1, H t) = ∫ t in slab r, t^m*F.total a r t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hz t (mt (@hs t) ht)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact setIntegral_congr_fun isCompact_Icc.measurableSet
      fun t ht => congrArg (t^m * ·) (F.flux_integral ha hb hr ht)
  rw [← hi,priceTerm]
  unfold G at he
  simp_rw [he, mul_left_comm (_ ^ m) (-Layer.size ν (F.width r))]
  rw [integral_const_mul]
  unfold H G
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
