/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LowMass

/-!
# Compare two size-biased laws above a positive cutoff
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S R : Slice)

def tilted (y : ℝ) := y*S.u y/S.M
def h (y : ℝ) := √(S.tilted y)

theorem tilted_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ S.tilted y :=
  (div_pos (mul_pos hy (S.u_pos hy)) S.M_pos).le

theorem h_square {y : ℝ} (hy : 0 < y) : S.h y^2 = S.tilted y :=
  sq_sqrt (S.tilted_nonneg hy)

theorem tilted_integrable : Integrable S.tilted ray :=
  (S.first_integrable.div_const _).congr (ae_of_all _ fun y => by
    dsimp only [tilted]
    rw [mul_comm])

theorem tilted_total : (∫ y, S.tilted y ∂ray) = 1 := by
  simp_rw [tilted,mul_comm _ (S.u _),integral_div]
  exact div_self S.M_pos.ne'

def tiltGap (r : ℝ) (y : ℝ) := (Ici r).indicator (fun z => |S.tilted z-R.tilted z|) y

def tiltGapSquare (r : ℝ) (y : ℝ) := (Ici r).indicator (fun z => (S.h z-R.h z)^2) y

def rootDistance (r : ℝ) := √(∫ y, S.tiltGapSquare R r y ∂ray)

theorem tiltGap_integrable (r : ℝ) : Integrable (S.tiltGap R r) ray :=
  (S.tilted_integrable.sub R.tilted_integrable).abs.indicator measurableSet_Ici

theorem tiltGapSquare_integrable (r : ℝ) : Integrable (S.tiltGapSquare R r) ray := by
  have hh (T : Slice) : AEStronglyMeasurable T.h ray :=
    T.tilted_integrable.aemeasurable.sqrt.aestronglyMeasurable
  refine ((S.tilted_integrable.add R.tilted_integrable).const_mul 2).mono'
    (((hh S).sub (hh R)).pow 2 |>.indicator measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases h : y ∈ Ici r
  · rw [tiltGapSquare,indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply,
      ← S.h_square hy,← R.h_square hy]
    nlinarith only [sq_nonneg (S.h y+R.h y)]
  · rw [tiltGapSquare,indicator_of_notMem h,norm_zero,Pi.add_apply]
    exact mul_nonneg two_pos.le (add_nonneg (S.tilted_nonneg hy) (R.tilted_nonneg hy))

theorem tiltGap_bound (r : ℝ) : (∫ y, S.tiltGap R r y ∂ray) ≤ 2*S.rootDistance R r := by
  have hi := (S.tilted_integrable.fun_add R.tilted_integrable).const_mul 2
  have he := integral_product_bound (S.tiltGapSquare_integrable R r) hi
    (S.tiltGap_integrable R r).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hh := mul_nonneg two_pos.le (add_nonneg (S.tilted_nonneg hy) (R.tilted_nonneg hy))
      by_cases h : y ∈ Ici r
      · rw [tiltGapSquare,tiltGap,indicator_of_mem h,indicator_of_mem h,sq_abs]
        refine ⟨sq_nonneg _,hh,?_⟩
        rw [← S.h_square hy,← R.h_square hy,sq_sub_sq,mul_pow]
        rw [mul_comm ((S.h y+R.h y)^2)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S.h y-R.h y)]) (sq_nonneg _)
      · rw [tiltGapSquare,tiltGap,indicator_of_notMem h,indicator_of_notMem h]
        exact ⟨le_rfl,hh,by simp⟩)
  have hg : 0 ≤ ∫ y, S.tiltGapSquare R r y ∂ray :=
    integral_nonneg (fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  apply le_of_sq_le_sq _ (mul_nonneg two_pos.le (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt hg]
  refine he.2.trans_eq ?_
  rw [integral_const_mul,integral_add S.tilted_integrable R.tilted_integrable,
    S.tilted_total,R.tilted_total]
  ring

end Slice

end
end LSV.Calibration.CIR
