/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesDrivers

/-!
# Strong calibration in the reciprocal CIR coordinate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace LSV.Calibration.V5
noncomputable section


open ProbabilityTheory OriginalLSVCoefficientValues LSV.Interval.Clock
open LSV.Interval (pathHorizon)
namespace CIRLoading

variable {H : Inputs} {O : Orders H} {B : Bounds O.potential (directions H)}
  {A : Target (data H)} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {S : Solution A B μ Q}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω)}
  {X W : Ω → Paths H.T} {ξ : Ω → ℝ × ℝ}

/-- The factor driver is prescribed first. The price noise is
−ρ dB̂ + √(1−ρ²) dB′. The returned state retains Y to expose the global estimates. -/
def Strong3.{u} (S : Solution A B μ Q) : Prop :=
  ∃ G : (ℝ × ℝ) × Paths H.T → Paths H.T, Measurable G ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → ℝ × ℝ) (W : Ω → Paths H.T),
      Measurable[ℱ (origin (data H))] ξ → HasLaw ξ (μ : Measure (ℝ × ℝ)) ν →
      BrownianPair (data H) ν ℱ W →
      let X := fun w => G (ξ w,W w)
      FactorDrivers.Realizes S ν (relativeCompletedFiltration ν ℱ) ξ (flipFirst ∘ W) X ∧
        ThreeHalves (pathHorizon H.T) H.pos H H.g₂ ν (relativeCompletedFiltration ν ℱ)
          (fun t w => (W w t).1) (fun t w => reciprocal H.g₂ (X w t).2)

theorem signed_price (S : Solution A B μ Q) (t x y : ℝ) :
    let a := (data H).cash S.p (t,x,y)
    (-(FactorDrivers.coefficients S).priceB (t,x,y)) = a*(-H.ρ) ∧
    (FactorDrivers.coefficients S).priceU (t,x,y) = a*√(1-H.ρ^2) := by
  exact ⟨(mul_neg _ _).symm,rfl⟩

theorem strong3_of_factor.{u} (hz : H.g₁ = 0)
    (h : FactorDrivers.StronglyRealizable.{u} S) : Strong3.{u} S := by
  obtain ⟨U,G,_,hg,hu⟩ := h
  have hm : Measurable (flipFirst (T := H.T)) :=
    ContinuousMap.measurable_iff_eval.2 (fun t =>
      (ContinuousMap.measurable_eval t).fst.neg.prodMk (ContinuousMap.measurable_eval t).snd)
  refine ⟨fun z => G (z.1,flipFirst z.2),
    hg.borel.comp (measurable_fst.prodMk (hm.comp measurable_snd)),?_⟩
  intro Ω _ ν _ ℱ ξ W hξ hμ hw
  have hh := hu ν ℱ ξ _ hξ hμ (flipped hw)
  exact ⟨hh,on_inputs hz hw hh⟩

theorem Orders.reciprocal_existence.{u} (O : Orders H) (hz : H.g₁ = 0)
    (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : O.Initial μ) :
    ∃ B : Bounds O.potential (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*O.endpoint/(1+O.endpoint)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S ∧ Strong3.{u} S := by
  obtain ⟨B,hB,S,h,hc,hs⟩ := O.existence.{u} A μ hi
  have h₀ := B.scaleIntegrable_of_bounded (A.prices μ) (C := scale H) (fun _ => le_rfl)
  have hl : LocalFactorBounds (FactorDrivers.independent (data H)) :=
    local_of_smooth (b := fun y => H.κ*(H.θ-y)) (e := fun y => H.σ*√y) (r := fun _ => 0)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
      (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hy => ne_of_gt hy)) contDiffOn_const
  exact ⟨B,hB,S,h,hc,hs,strong3_of_factor hz (FactorDrivers.strongly_realizable h
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) hl.unique h₀)⟩

end CIRLoading

end
end LSV.Calibration.V5
