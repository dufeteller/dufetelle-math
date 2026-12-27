/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Drivers
import LSV.StrongExistence.PlanarOneSidedUniqueness

/-!
# A sufficient pathwise uniqueness criterion for the autonomous factor
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

open Clock OriginalLSVCoefficientValues

/-- Apply the planar estimate to two copies of the scalar coordinate.
In particular, no regularity of the price equation enters this criterion. -/
theorem factorUnique_of_diagonal_bounds (h : PlanarLocalOneSidedBounds d.T d.factorRow d.factorRow) :
    FactorUnique d := by
  intro Ω _ ν _ ℱ W X Y hw hX hY _ _ _ _ hx hy h₀
  let ℱc := relativeCompletedFiltration ν ℱ
  have hc : relativeCompletedFiltration ν ℱc = ℱc := relativeCompletedFiltration_idempotent _ _
  let dup (Z : Ω → Paths d.T) (o : Ω) : Paths d.T :=
    ⟨fun t => ((Z o t).2,(Z o t).2),
      (Z o).continuous.snd.prodMk (Z o).continuous.snd⟩
  have ad {Z : Ω → Paths d.T} (ha : StronglyAdapted ℱ (fun t o => Z o t)) :
      StronglyAdapted ℱc (fun t o => dup Z o t) := fun t =>
    (((ha t).snd).prodMk (ha t).snd).mono (le_relativeCompletedFiltration ν ℱ t)
  have hc₁ (o : Ω) := continuous_fst.comp (W o).continuous
  have hc₂ (o : Ω) := continuous_snd.comp (W o).continuous
  have he {Z : Ω → Paths d.T} (ha : StronglyAdapted ℱ (fun t o => Z o t))
      (hs : FactorEquation d ν ℱ Z W) : FactorEquation d ν ℱc Z W :=
    HasTwoDriverCoordinate.pullback (d := pathHorizon d.T) (hT := d.T_pos)
      (X := Z) (μ := ν) ν ℱc hc ha hw.first.stronglyAdapted hw.second.stronglyAdapted hc₁ hc₂
      hs id measurable_id ⟨aemeasurable_id,Measure.map_id⟩
      (fun t => (measurable_id.mono (le_relativeCompletedFiltration ν ℱ t) le_rfl))
      hw.first.relativeCompleted hw.second.relativeCompleted hc₁ hc₂
      (ae_of_all _ fun _ _ => rfl) (ae_of_all _ fun _ _ => rfl)
  have hr := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  have hxy := planar_pathwise_unique_of_local_one_sided (d := pathHorizon d.T)
    (hT := d.T_pos) (μ := ν) hc _ _ h (dup X) (dup Y) (ad hX) (ad hY) _ _
    hw.first.relativeCompleted hw.second.relativeCompleted hc₁ hc₂
    (martingale_relativeCompleted_of_isFiniteMeasure ν ℱ _ hr)
    (he (Z := X) hX hx) (he (Z := Y) hY hy) (he (Z := X) hX hx) (he (Z := Y) hY hy)
    (h₀.mono fun _ h' => Prod.ext h' h')
  exact hxy.mono fun o ho t => by
    have heq := congrArg (fun z : Paths d.T => (z t).2) ho
    exact heq

end
end LSV.Interval
