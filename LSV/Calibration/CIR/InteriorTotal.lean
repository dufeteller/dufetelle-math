/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorInequality

/-!
# Vertical integration of the lower order terms without a mollifier loss
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}

open ProbabilityTheory
variable {m : Point → ℝ} {F G : Point → Cell → ℝ} {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


theorem Dom.total (hf : Dom m F) (hg : Dom m G) (hi : sliceInt Q m t)
    {r : Cell → ℝ} (hr : Integrable r (Q t)) (hrp : ∀ᵐ b ∂Q t, 0 ≤ r b)
    (h : ∀ᵐ b ∂Q t, ∀ Y, F (t,b) (X,Y) + |G (t,b) (X,Y)| ≤
      r b*bump n (coordinate P b.2-Y)) :
    (∫ Y, avg Q F (t,X,Y) + |avg Q G (t,X,Y)| ∂space R) ≤ ∫ b, r b ∂Q t := by
  let L := fun b Y => F (t,b) (X,Y) + |G (t,b) (X,Y)|
  have hl := hf.add hg.abs
  obtain ⟨A,ha,hA⟩ := hl.bound
  have hint : Integrable (Function.uncurry L) ((Q t).prod (space R)) := by
    refine ((hi.const_mul A).comp_fst (ν := space R)).mono' ?_ (ae_of_all _ fun p =>
      hA (t,p.1) (X,p.2))
    exact (hl.meas.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
  have he : Continuous (fun Y => avg Q F (t,X,Y) + |avg Q G (t,X,Y)|) :=
    ((hf.avg_cont hi).add (hg.avg_cont hi).abs).comp (continuous_const.prodMk continuous_id)
  refine le_trans (b := ∫ Y, ∫ b, L b Y ∂Q t ∂space R)
    (integral_mono (finite he) hint.integral_prod_right ?_) ?_
  · intro Y
    dsimp only [L,avg]
    rw [integral_add (hf.int hi _) (hg.int hi _).abs]
    exact add_le_add le_rfl (abs_integral_le_integral_abs)
  erw [← integral_integral_swap (f := L) hint]
  refine integral_mono_ae hint.integral_prod_left hr ?_
  filter_upwards [h,hrp,hint.prod_right_ae] with b hb hp hj
  have hi' := (bump_int n (coordinate P b.2)).const_mul (r b)
  refine (integral_mono hj hi'.integrableOn (hb)).trans
    ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun Y =>
      mul_nonneg hp (entropyScalarKernel_nonnegative _ _)) hi').trans ?_)
  rw [integral_const_mul,bump_mass,mul_one]

end InteriorDensity


end
end LSV.Calibration.CIR
