/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicProjection

/-!
# Logarithmic differentiation without a uniform lower bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative sectionDerivative_univ_iff)
open scoped ContDiff
namespace Projection
variable {f g : ℝ × ℝ → ℝ} {a : ℝ → ℝ}


theorem primitive_line (h : LocallyIntegrable a volume) :
    SectionDerivative univ (fun x => ∫ y in 0..x, a y) a := by
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨_,EventuallyEq.rfl,fun x y => ?_,
    (LocallyIntegrable.ae_hasDerivAt_integral h).mono fun _ hz => hz 0⟩
  let l := min 0 (min x y)
  let r := max 0 (max x y)
  have hl : l ≤ 0 := min_le_left ..
  have hr : 0 ≤ r := le_max_left ..
  have hi : IntervalIntegrable a volume l r :=
    intervalIntegrable_iff.2 ((h.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  apply (hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by rw [uIcc_of_le (hl.trans hr)]; exact ⟨hl,hr⟩)).mono
  rw [uIcc_of_le (hl.trans hr)]
  exact Icc_subset_Icc (min_le_right ..) (le_max_right ..)

variable {u v : ℝ → ℝ}

theorem log_derivative (hu : SectionDerivative univ u v) (hp : ∀ᵐ x, 0 < u x)
    (hi : LocallyIntegrable (fun x => v x / u x) volume) :
    SectionDerivative univ (fun x => log (u x)) (fun x => v x / u x) := by
  let b := fun x => v x/u x
  let I := fun x => ∫ y in 0..x, b y
  let e := fun x => exp (-I x)
  have ha : SectionDerivative univ I b := primitive_line hi
  have hc : SectionDerivative univ (fun _ => 0) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  have he : SectionDerivative univ e (fun x => e x * (-b x)) := by
    refine SectionDerivative.exp_of_log ?_ (fun _ => exp_pos _)
    simpa only [e,log_exp,zero_sub] using hc.sub ha
  have hh : SectionDerivative univ (fun x => u x * e x) (fun _ => 0) := by
    refine (hu.mul he).replace EventuallyEq.rfl ?_
    filter_upwards [hp] with x hx
    dsimp only [b]
    field_simp
    ring
  obtain ⟨hl,_,ht⟩ := (sectionDerivative_univ_iff ..).mp hh
  obtain ⟨c,hc'⟩ := LSV.ae_eq_constant_of_weak_derivative_zero _ hl (by
    intro ψ hψ hψ'
    simpa using (ht ψ hψ hψ').symm)
  have hk : SectionDerivative univ (fun _ => log c) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  refine (hk.sub (hc.sub ha)).replace ?_ (ae_of_all _ fun _ => by simp [b])
  filter_upwards [hp,hc'] with x hx hx'
  change u x * exp (-I x) = c at hx'
  rw [← hx',log_mul hx.ne' (exp_pos _).ne',log_exp]
  ring

end Projection
end
end LSV.Calibration.CIR
