/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedPriceBandTrace
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Read a local Sobolev price trace as an essentially bounded Bochner multiplier. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Continuous states with weak spatial derivatives have bounded Bochner representatives
on a price band, with the original weighted Sobolev bound. -/
theorem exists_weightedPriceSobolevBochnerBandTrace {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x)
    (u du : C(Icc (0 : ℝ) T,Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w))))
    (hD : ∀ (t : Icc (0 : ℝ) T) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, du t x*φ x) = -(∫ x, u t x*deriv φ x)) :
    let μ := volume.comap (Subtype.val : Icc a (a+1) → ℝ)
    let τ := volume.restrict (Ioc 0 T)
    ∃ G : Lp C(Icc a (a+1),ℝ) ⊤ τ, ‖G‖ ≤ (2*(Real.sqrt b)⁻¹)*max ‖u‖ ‖du‖ ∧
      ∀ᵐ t ∂τ, G t =ᵐ[μ] (fun x : Icc a (a+1) => u (projIcc 0 T hT t) x) := by
  intro μ τ
  obtain ⟨F,hF,_,hRep⟩ := exists_weightedPriceSobolevBandTrace hw hp a b hb hB u du hD
  refine ⟨boundedBochnerTimePath hT F,(norm_boundedBochnerTimePath_le hT F).trans hF,?_⟩
  let M := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := Icc a (a+1)) measurableSet_Icc
  filter_upwards [boundedBochnerTimePath_ae hT F] with t ht
  have h := M.quasiMeasurePreserving.ae (ae_restrict_of_ae (hRep (projIcc 0 T hT t)))
  apply (EventuallyEq.of_eq (congrArg (fun z : C(Icc a (a+1),ℝ) => (z : Icc a (a+1) → ℝ)) ht)).trans
  exact h.mono fun x hx => hx x.prop

end DufetelleMath.Analysis
