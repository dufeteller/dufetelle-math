/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationLocal

/-!
# Weak convergence of traces implies localized cancellation in the open strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}

namespace Window
variable (W : Window T R a) {E : ℕ → Equation T} (h : Controlled a E)


def NullTraces (E : ℕ → Equation T) := ∀ u, Regular u → ∀ t ∈ Icc 0 T,
  Tendsto (fun n => (E n).trace u t) atTop (𝓝 0)

theorem weak (hs : NullTraces E) : WeakSections (W.localize h) := by
  intro g hg
  have hm : MeasurableSet {z | Tendsto (fun n => (W.localize h n).convolve g z) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun
    (fun n => (W.localize h n).convolve_meas hg.continuous.measurable)
    (measurable_const (a := (0 : ℝ)))
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  refine ae_of_all _ fun x => ?_
  have hu : ContDiff ℝ ∞ (fun y => g (x-y)) := hg.comp (contDiff_const.sub contDiff_id)
  filter_upwards [ae_all_iff.mpr (fun n => W.sections h n hu),
    ae_restrict_mem measurableSet_Ioc] with t he ht
  have hl := (hs _ (W.regular hu) t (Ioc_subset_Icc_self ht)).const_mul (W.time t)
  rw [mul_zero] at hl
  exact hl.congr fun n => (he n).symm

include h in
theorem cancellation (hs : NullTraces E) :
    Tendsto (fun n => ∫ z, (W.time z.1*W.space z.2)^2 * ((E n).V z*(E n).U z)
      ∂Fisher.plane T) atTop (𝓝 0) := by
  obtain ⟨_,hU⟩ := (W.mass h).bound
  obtain ⟨_,hF⟩ := (W.source h).bound
  obtain ⟨_,hH⟩ := (W.flux h).bound
  refine (local_compensation (W.localize h) hU hF hH (W.weak h hs)).congr fun n => ?_
  rw [restrict_box,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [localize,columns,Packet.atIndex,diffusive,mass,cut]
    ring
  · intro z hz
    have hz' : z.2 ∉ tsupport W.space := fun hm => hz ⟨trivial,W.sx hm⟩
    simp [localize,columns,Packet.atIndex,diffusive,mass,cut,image_eq_zero_of_notMem_tsupport hz']

end Window


end Compensation

end
end LSV.Calibration.CIR
