/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyContinuity

/-!
# Temperature derivative of the partition with no derivative of the optimizer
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

variable (v : ι → ℝ) (x : ℝ)

theorem thermal_support (t s : Ioi (0:ℝ)) :
    (A.slice (t,v,x)).psi + (t.val-s.val)*A.entropy (t,v,x) ≤ (A.slice (s,v,x)).psi := by
  let R := A.slice (t,v,x)
  let S := A.slice (s,v,x)
  let g (y : ℝ) := R.u y * (A.U.mode.w y * A.logRatio (t,v,x) y)
  have he : S.reward R.u = fun y => R.reward R.u y + (t.val-s.val)*g y := by
    funext y
    have hh : S.weight R.u = R.L := R.mean_weight
    rw [Slice.reward,Slice.reward,hh,R.mean_weight]
    change R.u y * (R.F y - s.val * A.U.mode.w y * A.logRatio (t,v,x) y) =
      R.u y * (R.F y - t.val * A.U.mode.w y * A.logRatio (t,v,x) y) +
      (t.val-s.val)*(R.u y*(A.U.mode.w y*A.logRatio (t,v,x) y))
    ring
  have hi : Integrable g ray := A.entropy_integrable _
  have hc : S.Competitor R.u := ⟨R.competitor.nonnegative,R.integrable,R.probability,by
    rw [he]
    exact R.competitor.finite.add (hi.const_mul _)⟩
  have hm := hc.maximal
  rw [Slice.value,he,integral_add R.competitor.finite (hi.const_mul _),
    integral_const_mul,show (∫ y, R.reward R.u y ∂ray) = R.psi from R.attained] at hm
  exact hm

theorem thermal_diff (t : ℝ → Ioi (0:ℝ)) {r c : ℝ}
    (ht : HasDerivAt (fun z => (t z).val) c r) :
    HasDerivAt (fun z => (A.slice (t z,v,x)).psi) (-c*A.entropy (t r,v,x)) r := by
  let p (z : ℝ) := (A.slice (t z,v,x)).psi
  let a (z : ℝ) := (t z).val
  let E (z : ℝ) := A.entropy (t z,v,x)
  have hc : ContinuousAt t r := tendsto_subtype_rng.2 ht.continuousAt
  have he : ContinuousAt E r :=
    A.continuous_entropy.continuousAt.comp (hc.prodMk_nhds continuousAt_const)
  have hm := (hasDerivAt_iff_tendsto_slope.mp ht).neg
  have hl := hm.mul (tendsto_const_nhds (x := E r))
  have hu := hm.mul (he.tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ)))
  have h₁ := hl.min hu
  have h₂ := hl.max hu
  rw [min_self] at h₁
  rw [max_self] at h₂
  have hh (z : ℝ) : slope p r z ∈ Icc
      (min (-slope a r z*E r) (-slope a r z*E z))
      (max (-slope a r z*E r) (-slope a r z*E z)) := by
    have ha : -(a z-a r)*E r ≤ p z-p r := by
      unfold a p E
      linarith only [A.thermal_support v x (t r) (t z)]
    have hb : p z-p r ≤ -(a z-a r)*E z := by
      unfold a p E
      linarith only [A.thermal_support v x (t z) (t r)]
    simp only [slope_def_field,← neg_div,div_mul_eq_mul_div]
    rcases le_total 0 (z-r) with h|h
    · exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right ha h),
        (div_le_div_of_nonneg_right hb h).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (div_le_div_of_nonpos_of_le h hb),
      (div_le_div_of_nonpos_of_le h ha).trans (le_max_left _ _)⟩
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun z => (hh z).1) (fun z => (hh z).2))

end Stage

end
end LSV.Calibration.CIR
