/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousLaw

/-!
# Inserting an unused reference coordinate in a homogeneous function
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


def project : (Option ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (some i)

def extend (φ : (ι → ℝ) → ℝ) (p : Option ι → ℝ) := φ (project p)

namespace Homogeneous
variable (h : Homogeneous φ) {x : Option ι → ℝ}
include h
omit [DecidableEq ι] in
theorem extended : Homogeneous (extend φ) where
  smooth q hq := (h.smooth (project q) (fun i => hq (some i))).comp q (project (ι := ι)).contDiff.contDiffAt
  scale q hq r hr := h.scale (project q) (fun i => hq (some i)) r hr

theorem extended_partial (hx : ∀ i, 0 < x i) (j : Option ι) :
    partialAt (extend φ) j x = j.elim 0 (fun i => partialAt φ i (project x)) := by
  have hd := (h.smooth (project x) (fun i => hx (some i))).differentiableAt (by norm_num)
  have he : fderiv ℝ (extend φ) x = (fderiv ℝ φ (project x)).comp project :=
    (hd.hasFDerivAt.comp x project.hasFDerivAt).fderiv
  rw [partialAt,he,ContinuousLinearMap.comp_apply]
  cases j with
  | none =>
    have hz : project (basis (none : Option ι)) = 0 := by
      funext i
      change basis none (some i) = 0
      simp [basis]
    rw [hz,map_zero]
    rfl
  | some i =>
    have hs : project (basis (some i)) = basis i := by
      funext k
      change basis (some i) (some k) = _
      simp [basis]
    rw [hs]
    rfl

theorem extended_slope (hx : ∀ i, 0 < x i) (j : Option ι) (w : Option ι → ℝ) :
    fderiv ℝ (partialAt (extend φ) j) x w =
      j.elim 0 (fun i => fderiv ℝ (partialAt φ i) (project x) (project w)) := by
  have hp : ∀ᶠ q : Option ι → ℝ in 𝓝 x, ∀ i, 0 < q i := by
    exact eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (hx i))
  have he : partialAt (extend φ) j =ᶠ[𝓝 x] fun q =>
      j.elim 0 (fun i => partialAt φ i (project q)) :=
    hp.mono fun _ hq => h.extended_partial hq j
  rw [he.fderiv_eq]
  cases j with
  | none => simp
  | some i =>
    have hd := (h.partial_smooth (p := project x) (fun k => hx (some k)) i).differentiableAt
      one_ne_zero
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp x project.hasFDerivAt).fderiv w
end Homogeneous

end Chain.Many
end
end LSV.Calibration.CIR
