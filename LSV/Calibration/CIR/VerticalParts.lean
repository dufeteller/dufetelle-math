/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.VerticalScore
import LSV.Calibration.CIR.Endpoints

/-!
# Exact vertical integration by parts on the positive ray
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

def avg (f : ℝ → ℝ) := ∫ y, (A.slice w).u y * f y ∂ray

variable {f g : ℝ → ℝ}

theorem avg_congr (he : ∀ y > 0, f y = g y) : A.avg w f = A.avg w g := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [he y hy]

theorem avg_add (hf : A.U.mode.Growth f) (hg : A.U.mode.Growth g) :
    A.avg w (fun y => f y + g y) = A.avg w f + A.avg w g := by
  simp only [avg,mul_add]
  exact integral_add (hf.integrable w) (hg.integrable w)

theorem avg_sub (hf : A.U.mode.Growth f) (hg : A.U.mode.Growth g) :
    A.avg w (fun y => f y - g y) = A.avg w f - A.avg w g := by
  simp only [avg,mul_sub]
  exact integral_sub (hf.integrable w) (hg.integrable w)

theorem avg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    A.avg w (fun y => c*f y) = c*A.avg w f := by
  rw [avg,avg,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)

theorem avg_const (c : ℝ) : A.avg w (fun _ => c) = c := by
  rw [avg,integral_mul_const,Slice.probability,one_mul]

theorem avg_nonneg (h : ∀ y > 0, 0 ≤ f y) : 0 ≤ A.avg w f := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg ((A.slice w).u_pos hy).le (h y hy)

theorem avg_mono (hf : A.U.mode.Growth f) (hg : A.U.mode.Growth g)
    (h : ∀ y > 0, f y ≤ g y) : A.avg w f ≤ A.avg w g := by
  apply integral_mono_ae (hf.integrable w) (hg.integrable w)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_mul_of_nonneg_left (h y hy) ((A.slice w).u_pos hy).le

open Mode.Growth (const)
variable (hp : B.Polynomial)

include hp in
theorem vertical_parts (hf : A.U.mode.Growth f) (hg : A.U.mode.Growth g)
    (hd : ∀ y > 0, HasDerivAt f (g y) y) :
    A.avg w (fun y => (A.P.ν+y*A.g w B y)*f y + y*g y) = 0 := by
  let S := A.slice w
  let F y := y*(S.u y*f y)
  let G y := S.u y*((A.P.ν+y*A.g w B y)*f y + y*g y)
  have he (y : ℝ) (hy : 0 < y) : HasDerivAt F (G y) y := by
    have hh := (A.flux_dy w B hy).mul (hd y hy)
    rw [show F = (fun z => z*S.u z) * f from funext fun _ => (mul_assoc ..).symm]
    convert hh using 1
    dsimp only [G,S]
    ring
  have hi : Integrable G ray :=
    ((((const A.P.ν).add (Mode.Growth.id.mul (A.g_growth w B hp))).mul hf).add
      (Mode.Growth.id.mul hg)).integrable w
  apply integral_zero (hf.integrable w) hi
  refine ⟨1,one_pos,fun a ha b _ hab => ?_⟩
  have hh : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (IntegrableOn.mono_set hi (fun _ h => ha.1.trans h.1))
  have hc : ContinuousOn F (Icc a b) := fun y hy =>
    (he y (ha.1.trans_le hy.1)).continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc
      (fun y hy => he y (ha.1.trans hy.1)) hh]
  exact (abs_sub _ _).trans_eq (add_comm _ _)

end Stage

end
end LSV.Calibration.CIR
