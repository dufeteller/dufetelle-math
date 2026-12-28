/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutStrikeScoreContinuity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A selected full-rank scored put system gives a differentiable recalibration chart. -/

open InnerProductSpace MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- A square scored put Jacobian of full rank is an actual local chart
whenever the selected physical quotes have the scored derivative. The
derivative of any differentiable calibrated payoff is its sensitivity
composed with the inverse quote Jacobian. -/
theorem exists_scoredPutQuoteChart_of_det_ne_zero (μ : ι → Measure Ω)
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (strike : ι → ℝ)
    (Q : H → H) (P : H → ℝ) (J : H →L[ℝ] H) (p : H →L[ℝ] ℝ)
    (hQ : ContDiffAt ℝ 1 Q 0) (hD : HasFDerivAt Q J 0) (hP : HasFDerivAt P p 0)
    (hScore : ∀ i x, J x i = ⟪scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i),x⟫_ℝ)
    (hRank : (Matrix.of fun i j => scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i) j).det ≠ 0) :
    ∃ (C : OpenPartialHomeomorph H H) (E : H ≃L[ℝ] H),
      (C : H → H) = Q ∧ 0 ∈ C.source ∧ Q 0 ∈ C.target ∧ E.toContinuousLinearMap = J ∧
      ContDiffAt ℝ 1 C.symm (Q 0) ∧
      HasFDerivAt (fun z => P (C.symm z)) (p.comp E.symm.toContinuousLinearMap) (Q 0) := by
  let r (i : ι) := scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i)
  let M : Matrix ι ι ℝ := Matrix.of fun i j => r i j
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hJ : Φ M = J := by
    ext x : 1
    apply PiLp.ext
    intro i
    rw [hScore]
    rw [show (Φ M x).ofLp = Matrix.mulVec M x.ofLp from Matrix.ofLp_toEuclideanCLM M x]
    simp only [Matrix.mulVec,dotProduct,PiLp.inner_apply,Real.inner_apply,M,r,Matrix.of_apply]
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hRank)
  obtain ⟨U,hU⟩ := hU.map Φ.toMonoidHom
  let E := ContinuousLinearEquiv.ofUnit U
  have hE : E.toContinuousLinearMap = J := hU.trans hJ
  have hD' : HasFDerivAt Q E.toContinuousLinearMap 0 := hE.symm ▸ hD
  let C := hQ.toOpenPartialHomeomorph Q hD' (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hP₀ : C.symm (Q 0) = 0 := hQ.localInverse_apply_image hD' (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hInv : HasFDerivAt C.symm E.symm.toContinuousLinearMap (Q 0) :=
    (hQ.hasStrictFDerivAt' hD' (by norm_num : (1 : ℕ∞ω) ≠ 0)).to_localInverse.hasFDerivAt
  have hP' : HasFDerivAt P p (C.symm (Q 0)) := hP₀.symm ▸ hP
  exact ⟨C,E,rfl,hQ.mem_toOpenPartialHomeomorph_source hD' (by norm_num),
    hQ.image_mem_toOpenPartialHomeomorph_target hD' (by norm_num),hE,
    hQ.to_localInverse hD' (by norm_num),hP'.comp (Q 0) hInv⟩

end DufetelleMath.MathematicalFinance
