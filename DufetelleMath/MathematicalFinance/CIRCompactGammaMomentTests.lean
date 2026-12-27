/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs
import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Compact interior tests for original-gamma price moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem contDiffOn_gammaPDFReal_Ioi (ν rate : ℝ) :
    ContDiffOn ℝ ∞ (gammaPDFReal ν rate) (Ioi 0) := by
  have hPow : ContDiffOn ℝ ∞ (fun x : ℝ => x^(ν-1)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx => (show 0 < x from hx).ne'
  have hExp : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-(rate*x))) := by fun_prop
  have h := ((contDiffOn_const (c := rate^ν/Real.Gamma ν)).mul hPow).mul hExp.contDiffOn
  exact h.congr fun x hx => by
    rw [gammaPDFReal,ite_eq_left (show 0 ≤ x from hx.le)]

/-- Multiplication by the gamma density is smooth on a smooth factor profile
supported in the positive interior, including across the endpoints of its support. -/
theorem cirGamma_compactProfile_smooth (ν rate : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hC : HasCompactSupport u) (hI : tsupport u ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun y => u y*gammaPDFReal ν rate y) ∧
      HasCompactSupport (fun y => u y*gammaPDFReal ν rate y) ∧
      tsupport (fun y => u y*gammaPDFReal ν rate y) ⊆ Ioi 0 := by
  have hSub : tsupport (fun y => u y*gammaPDFReal ν rate y) ⊆ tsupport u := tsupport_mul_subset_left
  refine ⟨?_,hC.of_isClosed_subset (isClosed_tsupport _) hSub,hSub.trans hI⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport u
  · have hGamma := ((contDiffOn_gammaPDFReal_Ioi ν rate) x (hI hx)).contDiffAt
      (isOpen_Ioi.mem_nhds (hI hx))
    exact hu.contDiffAt.mul hGamma
  · have hE : (fun y => u y*gammaPDFReal ν rate y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport u) |>.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hE

end DufetelleMath.MathematicalFinance
