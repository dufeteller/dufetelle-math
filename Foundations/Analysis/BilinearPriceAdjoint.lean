/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticPriceDiscs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The derivative and uniform half-ball estimate for a locally bilinear price. -/

open Filter
open scoped NNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {H E D : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A price given locally by a continuous bilinear pairing. Its derivative
adds the variations of the two arguments with the other argument frozen. -/
def IsBilinearPriceAt (y₀ : D) (B : H →L[ℝ] E →L[ℝ] ℝ)
    (x : D → H) (Z : D → E) (f : D → ℝ) : Prop :=
  let adj := (B.flip (Z y₀)).comp (fderiv ℝ x y₀) + (B (x y₀)).comp (fderiv ℝ Z y₀)
  (f =ᶠ[𝓝 y₀] fun y => B (x y) (Z y)) ∧
    AnalyticAt ℝ f y₀ ∧ HasFDerivAt f adj y₀ ∧
    ∃ r : ℝ≥0, ∃ P : ℝ, 0 < r ∧ 0 ≤ P ∧ HasAnalyticPriceDiscs f y₀ r P ∧
      ∀ v : D, ‖v‖ ≤ (r : ℝ)/2 →
        |f (y₀+v) - f y₀ - adj v| ≤ 2*P*‖v‖^2/(r : ℝ)^2

theorem isBilinearPriceAt_of_eventuallyEq {y₀ : D} {B : H →L[ℝ] E →L[ℝ] ℝ}
    {x : D → H} {Z : D → E} {f : D → ℝ}
    (hx : AnalyticAt ℝ x y₀) (hZ : AnalyticAt ℝ Z y₀)
    (hf : f =ᶠ[𝓝 y₀] fun y => B (x y) (Z y)) :
    IsBilinearPriceAt y₀ B x Z f := by
  have ha : AnalyticAt ℝ f y₀ := ((B.analyticAt_bilinear _).comp₂ hx hZ).congr hf.symm
  have hd : HasFDerivAt f ((B.flip (Z y₀)).comp (fderiv ℝ x y₀) +
      (B (x y₀)).comp (fderiv ℝ Z y₀)) y₀ := by
    rw [add_comm]
    exact (B.hasFDerivAt_of_bilinear hx.differentiableAt.hasFDerivAt
      hZ.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hf
  obtain ⟨r,P,hr,hP,hdisc⟩ := exists_analyticPriceDiscs ha
  refine ⟨hf,ha,hd,r,P,hr,hP,hdisc,fun v hv => ?_⟩
  have hb := hdisc.remainder hr hP hv
  rw [hd.fderiv] at hb
  exact hb

end DufetelleMath.Analysis
