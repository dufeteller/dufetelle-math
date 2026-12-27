/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedEnergy
import LSV.Calibration.CIR.MeanSections

/-!
# Differentiating the compensated logarithm at fixed dual parameters
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

open Truncation
variable {r : ℝ}


def cutProbe (hr : 0 < r) : Curve.Probe where
  f _ := cut A.P.ν r
  d _ _ := 0
  mf _ := (cut_growth (m := A.U.mode) A.P.positive hr).measurable
  md _ := measurable_const
  derivative _ _ _ := hasDerivAt_const _ _
  bound := by
    have hc := Truncation.cap_pos A.P.positive
    refine ⟨_,hc,fun _ y hy => ?_⟩
    obtain ⟨ha,hb,_⟩ := cut_bounds A.P.positive hr hy
    rw [abs_of_nonneg ha,abs_zero]
    exact ⟨hb.trans (le_mul_of_one_le_right hc.le (by linarith)),by positivity⟩

theorem massR_diff (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun z => A.massR (t,v,z) r)
      (A.workR (t,v,x) r + (A.horizontal t v).logM x * A.massR (t,v,x) r) x := by
  let C := A.horizontal t v
  have hc := cut_growth (m := A.U.mode) A.P.positive hr
  have hg := A.xScore_growth (t,v,x)
  have he : A.workR (t,v,x) r + C.logM x * A.massR (t,v,x) r =
      ∫ y, C.transport (A.cutProbe hr) x y ∂ray := by
    rw [workR,massR,← A.avg_const_mul (t,v,x),← A.avg_add _ (hc.mul hg)
      ((Mode.Growth.const _).mul hc)]
    apply integral_congr_ae
    filter_upwards with y
    change (C.S x).u y * (cut A.P.ν r y * (C.f x y - C.logM x) + C.logM x * cut A.P.ν r y) =
      (C.S x).u y * (C.f x y * cut A.P.ν r y + 0)
    ring
  change HasDerivAt _ (A.workR _ r + C.logM x * _) _
  rw [he]
  exact (C.average_diff (A.cutProbe hr) x).2

theorem proxy_diff (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun z => A.proxy (t,v,z) r) (A.motion (t,v,x) r) x := by
  let C := A.horizontal t v
  have hm : HasDerivAt (fun z => A.M (t,v,z)) (C.Mx x) x := (C.mean_diff x).2
  have he := (hm.log (A.M_pos _).ne').sub (((A.massR_diff t v hr x).add
    (hm.const_mul r)).log (A.denom_pos (t,v,x) hr).ne')
  convert he using 1
  · rfl
  unfold motion
  change _ = C.Mx x / A.M (t,v,x) -
    (A.workR (t,v,x) r + C.Mx x / A.M (t,v,x) * A.massR (t,v,x) r + r * C.Mx x) /
      (A.massR (t,v,x) r + r*A.M (t,v,x))
  have hd := A.denom_pos (t,v,x) hr
  have hh := A.M_pos (t,v,x)
  field_simp
  ring
end Stage

end
end LSV.Calibration.CIR
