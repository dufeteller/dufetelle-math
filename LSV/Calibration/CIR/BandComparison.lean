/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CashBudget
import LSV.Calibration.CIR.Realization

/-!
# From deterministic band estimates to fixed-law uniqueness and strong realization
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


theorem WeakSolution.band_unique.{u} (hs : h.WeakSolution L) (hb : h.CashBudget c) :
    Unique.{u} h L c := by
  intro Ω _ ν _ ℱ W X Y hc hw hx hy hX hY hXa hYa hF hG hP hQ hinit
  let H := pathHorizon D.T
  let : Fact (0 ≤ H.T) := ⟨D.pos.le⟩
  have hi {Z : Ω → Paths D.T} (hz : HasLaw Z (L : Measure _) ν) :
      ∀ᵐ o ∂ν, ∀ t, 0 ≤ (Z o t).2 :=
    ae_of_ae_map hz.aemeasurable (hz.map_eq.symm ▸ hs.nonnegative)
  have he := factor_unique hc hw hXa hYa (hi hX) (hi hY) hF hG hinit
  obtain ⟨χ,hχ,hmono,hend,hχX,hχY,_⟩ :=
    exists_open_factor_localizers D.pos.le ν ℱ X Y hXa hYa univ isOpen_univ
      (ae_of_all _ fun _ _ => mem_univ _)
  have hBU := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  refine cash_unique (d := H) (hT := D.pos) (h.cashRow c) (fun _ => rfl)
    ν ℱ hc X Y hXa hYa _ _ hw.first hw.second
    (fun o => continuous_fst.comp (W o).continuous) (fun o => continuous_snd.comp (W o).continuous)
    hBU hP hQ hinit he χ hχ hmono hend hχX hχY ?_
  intro a b n s t hδ _
  exact hs.band hb hx hy hX hY he s t hδ (K := n+1) (by positivity) (χ n) (hχX n) (hχY n)

theorem WeakSolution.band_strong.{u} (hs : h.WeakSolution L) (hb : h.CashBudget c) :
    StronglyRealizable.{u} h L c :=
  hs.realization (hs.band_unique hb)

end Limit

end Sequence

end
end LSV.Calibration.CIR
