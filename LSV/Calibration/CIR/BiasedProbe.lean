/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ActualCenter
import LSV.Calibration.V5.PriceParts

/-!
# Continuous differentiability of a size-biased conditional expectation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

def quotient (P : Probe) (x : ℝ) := C.average P x / (C.S x).M

theorem average_eq_mass (P : Probe) (x : ℝ) : C.average P x = (C.S x).L * C.mass P x := by
  simp only [average,Slice.u,mul_assoc,integral_const_mul,mass,raw,Ψ]

theorem quotient_eq (P : Probe) :
    C.quotient P = fun z => C.mass P z / C.mass Probe.factor z := by
  funext z
  change C.average P z / C.average Probe.factor z = _
  rw [C.average_eq_mass,C.average_eq_mass,mul_div_mul_left _ _ (C.S z).L_pos.ne']

theorem mass_smooth (h : ∀ y > 0, Continuous (fun z => C.slope z y))
    (P : Probe) (hp : ∀ y > 0, Continuous (fun z => P.d z y)) :
    ContDiff ℝ 1 (C.mass P) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (C.differentiate P x).2.differentiableAt,?_⟩
  rw [show _root_.deriv (C.mass P) = fun x => ∫ y, C.flow P x y ∂ray from
    funext fun _ => (C.differentiate P _).2.deriv]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨B,hB,hb⟩ := C.flow_bound P x
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun z => (C.differentiate P z).1.aestronglyMeasurable)
    (hb.mono fun _ hz => (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hz _ hy)
    hB ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hr := (C.raw_derivative x hy).continuousAt
  exact ((hr.mul (h y hy).continuousAt).mul (P.derivative x y hy).continuousAt).add
    (hr.mul (hp y hy).continuousAt)

theorem quotient_smooth (h : ∀ y > 0, Continuous (fun z => C.slope z y))
    (P : Probe) (hp : ∀ y > 0, Continuous (fun z => P.d z y)) :
    ContDiff ℝ 1 (C.quotient P) := by
  rw [C.quotient_eq]
  refine (C.mass_smooth h P hp).div (C.mass_smooth h _ (fun _ _ => continuous_const)) ?_
  intro x
  have hh : 0 < C.average Probe.factor x := (C.S x).M_pos
  rw [C.average_eq_mass] at hh
  exact (pos_of_mul_pos_right hh (C.S x).L_pos.le).ne'

def centeredFlow (P : Probe) (x y : ℝ) :=
  (C.S x).u y * (C.H x y * P.f x y + P.d x y)

theorem quotient_diff (P : Probe) (x : ℝ) :
    Integrable (C.centeredFlow P x) ray ∧
    HasDerivAt (C.quotient P) ((∫ y, C.centeredFlow P x y ∂ray) / (C.S x).M) x := by
  obtain ⟨hi,hd⟩ := C.average_diff P x
  have hj : Integrable (fun y => (C.S x).u y * P.f x y) ray := by
    simpa only [Slice.u,mul_assoc,raw,Ψ] using
      (C.mass_integrable P x).const_mul (C.S x).L
  have he : C.centeredFlow P x = fun y =>
      C.transport P x y - (C.S x).u y * P.f x y * C.logM x := by
    funext y
    unfold centeredFlow transport H
    ring
  rw [he]
  refine ⟨hi.sub (hj.mul_const _),?_⟩
  rw [integral_sub hi (hj.mul_const _),integral_mul_const]
  convert hd.div (C.mean_diff x).2 (C.S x).M_pos.ne' using 1
  · rfl
  unfold logM average
  have := (C.S x).M_pos
  field_simp

end Curve

end
end LSV.Calibration.CIR
