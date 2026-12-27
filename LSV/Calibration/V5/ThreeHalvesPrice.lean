/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesPair
import LSV.Calibration.V5.ThreeHalvesDensity

/-!
# Strong realization with prescribed price and orthogonal Brownian inputs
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

/-- The Brownian driver W of the price is the first specified input.
The reciprocal variance is driven by −ρ W + √(1−ρ²) W⊥. -/
def StrongPrice3.{u} (S : Solution A B μ Q) : Prop :=
  ∃ G : (ℝ × ℝ) × Paths H.T → Paths H.T, Measurable G ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω))
      (ξ : Ω → ℝ × ℝ) (W : Ω → Paths H.T),
      Measurable[ℱ (origin (data H))] ξ → HasLaw ξ (μ : Measure (ℝ × ℝ)) ν →
      BrownianPair (data H) ν ℱ W →
      let X := fun w => G (ξ w,W w)
      Realizes S ν (relativeCompletedFiltration ν ℱ) ξ (flipSecond ∘ W) X ∧
        ThreeHalves (pathHorizon H.T) H.pos H H.g₂ ν (relativeCompletedFiltration ν ℱ)
          (driver3 H W) (fun t w => reciprocal H.g₂ (X w t).2)

theorem strong3_of_price.{u} (hz : H.g₁ = 0)
    (h : StronglyRealizable.{u} S) : StrongPrice3.{u} S := by
  obtain ⟨U,G,_,hg,hu⟩ := h
  have hm : Measurable (flipSecond (T := H.T)) :=
    ContinuousMap.measurable_iff_eval.2 (fun t =>
      (ContinuousMap.measurable_eval t).fst.prodMk (ContinuousMap.measurable_eval t).snd.neg)
  refine ⟨fun z => G (z.1,flipSecond z.2),
    hg.borel.comp (measurable_fst.prodMk (hm.comp measurable_snd)),?_⟩
  intro Ω _ ν _ ℱ ξ W hξ hμ hw
  have hh := hu ν ℱ ξ _ hξ hμ (flipped_second hw)
  exact ⟨hh,on_price_inputs hz hw hh⟩


theorem power_change {g v : ℝ} (hv : 0 < v) (p : ℝ) :
    reciprocal g v ^ p = (g^2)^p * v^(-p) := by
  rw [reciprocal,div_rpow (sq_nonneg _) hv.le,rpow_neg hv.le,div_eq_mul_inv]

def toCIR (hg : 0 < H.g₂) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  μ.map (Change.plane hg)

theorem initial3 (O : Orders H) (hg : 0 < H.g₂)
    (hy : ∀ᵐ z ∂μ.toMeasure, 0 < z.2)
    (hx : Integrable (fun z => exp z.1) μ.toMeasure)
    (hm : Integrable (fun z => z.2^(-O.m)) μ.toMeasure)
    (hp : Integrable (fun z => z.2^O.p) μ.toMeasure) :
    O.Initial (toCIR (H := H) hg μ) := by
  have he : MeasurePreserving (Change.plane hg) μ.toMeasure (toCIR (H := H) hg μ).toMeasure :=
    ⟨(Change.plane hg).measurable,rfl⟩
  have hm' (p : ℝ) (hi : Integrable (fun z => z.2^(-p)) μ.toMeasure) :
      Integrable (fun z => z.2^p) (toCIR (H := H) hg μ).toMeasure := by
    apply (he.integrable_comp (measurable_snd.pow_const p).aestronglyMeasurable).mp
    apply (hi.const_mul ((H.g₂^2)^p)).congr
    filter_upwards [hy] with z hz
    exact (power_change hz p).symm
  refine ⟨?_,(he.integrable_comp measurable_fst.exp.aestronglyMeasurable).mp hx,hm' _ hm,
    hm' _ (by simpa only [neg_neg] using hp)⟩
  rw [← he.map_eq,ae_map_iff he.measurable.aemeasurable (by measurability)]
  exact hy.mono fun _ hz => div_pos (sq_pos_of_pos hg) hz

theorem Orders.from_reciprocal.{u} (O : Orders H) (hz : H.g₁ = 0)
    (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hy : ∀ᵐ z ∂μ.toMeasure, 0 < z.2)
    (hx : Integrable (fun z => exp z.1) μ.toMeasure)
    (hm : Integrable (fun z => z.2^(-O.m)) μ.toMeasure)
    (hp : Integrable (fun z => z.2^O.p) μ.toMeasure) :
    let ν := toCIR (H := H) (pure hz) μ
    ∃ B : Bounds O.potential (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*O.endpoint/(1+O.endpoint)) ∧
      ∃ S : Solution A B ν (A.prices ν), Selected S ∧ S.Calibrated ∧
        StrongPrice3.{u} S ∧ Strong3.{u} S := by
  intro ν
  obtain ⟨B,hB,S,h,hc,hs,hr⟩ := O.reciprocal_existence.{u} hz A ν
    (initial3 O (pure hz) hy hx hm hp)
  exact ⟨B,hB,S,h,hc,strong3_of_price hz hs,hr⟩

end CIRLoading

end
end LSV.Calibration.V5
