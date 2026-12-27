/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationSymmetry

/-!
# Energy pairing without a time derivative of the densities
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

variable {g : ℝ → ℝ} (L : Layer T R)

namespace Layer


def convolve (g : ℝ → ℝ) (z : Site) :=
  ∫ y, L.U (z.1,y)*g (z.2-y) ∂space R

theorem convolve_meas (hg : Measurable g) : Measurable (L.convolve g) := by
  have hm : Measurable (fun p : Site × ℝ => L.U (p.1.1,p.2)*g (p.1.2-p.2)) :=
    (L.U.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.comp (measurable_fst.snd.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def source (g : ℝ → ℝ) (z : Site) :=
  ∫ w in past z.1, kernel L.toColumns g z.2 w ∂box T R

theorem source_meas (hg : ContDiff ℝ ∞ g) : Measurable (L.source g) := by
  let G := fun p : Site × Site =>
    if p.2.1 ≤ p.1.1 then kernel L.toColumns g p.1.2 p.2 else 0
  have hm : Measurable G :=
    ((kernel_meas L.toColumns hg).comp (measurable_fst.snd.prodMk measurable_snd)).ite
      (measurableSet_le measurable_snd.fst measurable_fst.fst) measurable_const
  have he : L.source g = fun z => ∫ w, G (z,w) ∂box T R := by
    funext z
    rw [source,← integral_indicator (show MeasurableSet (past z.1) from
      measurable_fst measurableSet_Iic)]
    rfl
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem primitive (hg : ContDiff ℝ ∞ g) :
    L.convolve g =ᵐ[box T R] L.source g := by
  have hm := measurableSet_eq_fun (L.convolve_meas hg.continuous.measurable) (L.source_meas hg)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  refine ae_of_all _ fun x => ?_
  have h := L.balance (fun y => g (x-y)) (hg.comp (contDiff_const.sub contDiff_id))
  rw [test_shift _ hg] at h
  exact h

theorem energy (hg : ContDiff ℝ ∞ g) (he : Function.Even g) :
    (∫ z, L.F z*L.convolve g z + L.H z*L.convolve (deriv g) z +
      L.V z*L.convolve (deriv (deriv g)) z ∂box T R) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (L.cancellation hg he)
  filter_upwards [L.primitive hg,L.primitive hg.deriv',L.primitive hg.deriv'.deriv']
    with z h₀ h₁ h₂
  rw [h₀,h₁,h₂]
  exact (pair_formula L.toColumns hg z (past z.1)).symm

end Layer

end Compensation

end
end LSV.Calibration.CIR
