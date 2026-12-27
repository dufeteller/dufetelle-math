/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedBand

/-!
# Pathwise comparison before identifying the two joint laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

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


open LSV.Interval (point measurable_point)
open Physical
variable {g k : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {ξ : Ω → ℝ × ℝ}


/-- The dissipative reference need not be either of the paths being compared. -/
theorem SharedBudget.compare (hb : h.SharedBudget c)
    (hc : relativeCompletedFiltration ν ℱ = ℱ) (hw : V5.BrownianPair (D.data P) ν ℱ W)
    (hx : g.Realizes L c ν ℱ ξ W X) (hy : k.Realizes Q c ν ℱ ξ W Y)
    (ex : h.SameMean g) (ey : h.SameMean k) : X =ᵐ[ν] Y := by
  let H := pathHorizon D.T
  let : Fact (0 ≤ H.T) := ⟨D.pos.le⟩
  have hinit : ∀ᵐ o ∂ν, X o (origin D) = Y o (origin D) :=
    (hx.initial.and hy.initial).mono fun _ ho => ho.1.trans ho.2.symm
  have he := factor_unique hc hw hx.adapted hy.adapted hx.nonnegative hy.nonnegative
    hx.factor hy.factor hinit
  obtain ⟨χ,hχ,hmono,hend,hχX,hχY,_⟩ :=
    exists_open_factor_localizers D.pos.le ν ℱ X Y hx.adapted hy.adapted univ isOpen_univ
      (ae_of_all _ fun _ _ => mem_univ _)
  have hBU := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  refine cash_unique (d := H) (hT := D.pos) (h.cashRow c) (fun _ => rfl)
    ν ℱ hc X Y hx.adapted hy.adapted _ _ hw.first hw.second
    (fun o => continuous_fst.comp (W o).continuous) (fun o => continuous_snd.comp (W o).continuous)
    hBU (hx.fixed_cash ex hc) (hy.fixed_cash ey hc) hinit he χ hχ hmono hend hχX hχY ?_
  intro a b n s t hδ _
  exact hb.band hx hy ex ey he s t hδ (K := n+1) (by positivity) (χ n) (hχX n) (hχY n)

end Curve
end Reference
end
end LSV.Calibration.CIR
