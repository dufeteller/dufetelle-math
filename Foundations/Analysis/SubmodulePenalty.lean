/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.KernelPenaltyNorm

/-! A bounded observation into a closed subspace admits the canonical
isometric inclusion as a scaled section whenever the observation
restricts to a scalar multiple of the identity. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] (W : Submodule ℝ V)
  (A : V →L[ℝ] V →L[ℝ] ℝ) (P : V →L[ℝ] W)

noncomputable def submodulePenaltyForm (c : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  A + c • hilbertPivotMass P

theorem submodulePenaltyForm_kernel (c : ℝ) {u : V} (hu : P u = 0) :
    submodulePenaltyForm W A P c u = A u :=
  add_hilbertPivotMass_apply_of_kernel A P c hu

theorem norm_submodulePenaltyForm_le {c R K : ℝ} (ha : ‖A‖ ≤ K)
    (hp : ‖P‖ ≤ R) (hc : 0 ≤ c) :
    ‖submodulePenaltyForm W A P c‖ ≤ K + c*R^2 :=
  norm_add_hilbertPivotMass_le A P ha hp hc

theorem submodulePenaltyForm_garding (S : V →L[ℝ] H)
    {κ β K δ m : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hd : 0 < δ) (hm : δ ≤ m)
    (ha : ‖A‖ ≤ K) (hs : ‖S‖ ≤ 1) (hp : ∀ w : W, P w.val = m • w)
    (hg : ∀ u, P u = 0 → κ*‖u‖^2 ≤ A u u + β*‖S u‖^2) (u : V) :
    κ/4*‖u‖^2 ≤ submodulePenaltyForm W A P (kernelPenalty κ β K δ) u u + 2*β*‖S u‖^2 :=
  garding_of_kernel_penalty A S P W.subtypeL hk hb hd hm ha hs (fun _ => le_rfl) hp hg u

end DufetelleMath.Analysis
