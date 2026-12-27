/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassLaw

/-!
# Partial derivatives and Euler identity for degree-one functions on positive masses
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Chain.Many
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ} {o : ι}
  {φ : (ι → ℝ) → ℝ} {p v : ι → ℝ}

open Truncated.Expr (basis)

/-- No derivative is imposed at the vertex of the cone. -/
structure Homogeneous (φ : (ι → ℝ) → ℝ) : Prop where
  smooth : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ContDiffAt ℝ 2 φ p
  scale : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ r : ℝ, 0 < r → φ (r • p) = r*φ p

def partialAt (φ : (ι → ℝ) → ℝ) (i : ι) (p : ι → ℝ) :=
  fderiv ℝ φ p (basis i)

theorem partial_meas (φ : (ι → ℝ) → ℝ) (i : ι) : Measurable (partialAt φ i) := by
  have hc : Continuous (fun f : (ι → ℝ) →L[ℝ] ℝ => f (basis i)) :=
    continuous_id.clm_apply continuous_const
  exact hc.measurable.comp (measurable_fderiv ℝ φ)

theorem expand (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, L (basis i)*v i := by
  have he : ∑ i, v i • basis i = v := by
    funext j
    simp [Finset.sum_apply,basis]
  calc
    L v = L (∑ i, v i • basis i) := congrArg L he.symm
    _ = _ := by simp [map_sum,mul_comm]

namespace Homogeneous
variable (h : Homogeneous φ)
include h

theorem partial_smooth (hp : ∀ i, 0 < p i) (j : ι) :
    ContDiffAt ℝ 1 (partialAt φ j) p :=
  ((h.smooth p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

omit [DecidableEq ι] in
theorem lift_eq (o : ι) (hp : ∀ i, 0 < p i) : lift φ o p = φ p := by
  have hq : quot p o = (p o)⁻¹ • p := by
    funext i
    simp [quot,div_eq_mul_inv,mul_comm]
  rw [lift,hq,h.scale p hp _ (inv_pos.mpr (hp o)),mul_inv_cancel_left₀ (hp o).ne']

omit [DecidableEq ι] in
theorem directional (hp : ∀ i, 0 < p i) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => φ (p + t • v)) (fderiv ℝ φ p v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hf : HasFDerivAt φ (fderiv ℝ φ p) (p+(0:ℝ) • v) := by
    simpa using ((h.smooth p hp).differentiableAt (by norm_num)).hasFDerivAt
  exact hf.comp_hasDerivAt (f := fun t : ℝ => p + t • v) 0 hd

omit [DecidableEq ι] in
theorem euler (hp : ∀ i, 0 < p i) : fderiv ℝ φ p p = φ p := by
  have hd := h.directional hp p
  have hg : HasDerivAt (fun t : ℝ => (1+t)*φ p) (φ p) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (φ p)
  apply hd.unique
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
  exact (by simpa only [add_smul,one_smul] using h.scale p hp (1+t) (by linarith))

end Homogeneous

end Chain.Many
end
end LSV.Calibration.CIR
