/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousMass

/-!
# Euler and trajectory chain rules derived from C² homogeneity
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

namespace Homogeneous
variable (h : Homogeneous φ)
include h

omit [DecidableEq ι] in
theorem rescale (hp : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    fderiv ℝ φ (r • p) v = fderiv ℝ φ p v := by
  have hd := h.directional (p := r • p) (fun i => mul_pos hr (hp i)) (r • v)
  rw [map_smul,smul_eq_mul] at hd
  apply mul_left_cancel₀ hr.ne'
  apply hd.unique
  refine ((h.directional hp v).const_mul r).congr_of_eventuallyEq ?_
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (p+t • v) i := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => (p+t • v) i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hp i))
  filter_upwards [hu] with t ht
  rw [← h.scale _ ht _ hr,smul_add,smul_comm r t]

theorem invariant (o : ι) (hp : ∀ i, 0 < p i) (j : ι) :
    partialAt φ j (quot p o) = partialAt φ j p := by
  have hq : quot p o = (p o)⁻¹ • p := by
    funext i
    simp [quot,div_eq_mul_inv,mul_comm]
  rw [partialAt,hq,h.rescale hp (inv_pos.mpr (hp o)),partialAt]

theorem law (o : ι) (ha : ∀ i, 0 < a i) :
    ∃ L, Law a b L o φ (partialAt φ) := by
  have hc : ContDiffOn ℝ 1 φ (Icc a b) := fun p hp =>
    ((h.smooth p (fun i => (ha i).trans_le (hp.1 i))).of_le (by norm_num)).contDiffWithinAt
  obtain ⟨L,hL⟩ := bounds hc
  refine ⟨L,hL,?_,?_⟩
  · intro p hp hq
    have hh := Truncated.Expr.positive o ha hp hq
    rw [h.lift_eq o hh,← h.euler hh,expand]
    simp only [h.invariant o hh]
    rfl
  intro f t v hp hq hf
  have hh := Truncated.Expr.positive o ha hp hq
  have ht : ∀ᶠ s in 𝓝 t, ∀ i, 0 < f s i :=
    eventually_all.mpr fun i => (hf i).continuousAt.eventually (lt_mem_nhds (hh i))
  have hd : HasDerivAt f v t := hasDerivAt_pi.mpr hf
  have he := ((h.smooth _ hh).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hd
  rw [expand] at he
  simp only [h.invariant o hh]
  exact he.congr_of_eventuallyEq (ht.mono fun _ hw => h.lift_eq o hw)

end Homogeneous

end Chain.Many
end
end LSV.Calibration.CIR
