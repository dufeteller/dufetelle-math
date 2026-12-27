/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StochasticEquation
import LSV.Calibration.V5.PathSDE

/-!
# Brownian reconstruction under positivity almost everywhere in time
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


open LSV.Interval (martingale_completed integral_version)
open V5.Equation.PathLaw (correlationProcess progressive correlation_bound)
namespace PathLaw
variable {h} (W₀ : h.PathLaw L)

include W₀

theorem path_integrability :
    ∀ᵐ z ∂(L : Measure (Paths D.T)),
      IntegrableOn (fun s => along (D.data P) (Physical.price D h.p) s z) (Ioc 0 D.T) ∧
      IntegrableOn (fun s => along (D.data P) (D.data P).b s z) (Ioc 0 D.T) ∧
      IntegrableOn (fun s => (along (D.data P) (D.data P).eta s z)^2) (Ioc 0 D.T) := by
  obtain ⟨hv,hb,he,_⟩ := h.characteristics
  have aux {g : Point → ℝ} (hm : Measurable g) (hi : Integrable g ((D.model P).occupation h.p)) :
      ∀ᵐ z ∂(L : Measure (Paths D.T)), IntegrableOn (fun s => along (D.data P) g s z) (Ioc 0 D.T) :=
    by
      have hh : Integrable (fun w : ℝ × Paths D.T => along (D.data P) g w.1 w.2)
          ((D.model P).clock.prod (L : Measure (Paths D.T))) := W₀.pull_integrable hm hi
      exact hh.prod_left_ae.mono fun _ hz => hz.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact (aux (Physical.entries_measurable D P h.p h.measurable 0) hv).and
    ((aux (D.data P).mb hb).and (aux ((D.data P).meta'.pow_const (2:ℕ)) he))

set_option maxHeartbeats 1600000 in
theorem sde :
    Nonempty (WeakSDE h L) := by
  let : Fact ((0:ℝ) ≤ (pathHorizon D.T).T) := ⟨D.pos.le⟩
  let diff := W₀.diffusion
  have hf (t : Icc (0:ℝ) D.T) (z : Paths D.T) : diff.density 1 t z =
      correlationProcess (D.data P) t z * sqrt (diff.density 0 t z) * sqrt (diff.density 2 t z) := by
    let w := (D.data P).anchored (t.val,z t)
    have hw : w ∈ (D.data P).domain := (D.data P).anchored_mem (w := (t.val,z t)) t.property
    change (D.data P).rho w * (D.data P).eta w * sqrt (Physical.price D h.p w) =
      (D.data P).rho w * sqrt (Physical.price D h.p w) * sqrt ((D.data P).eta w ^ 2)
    rw [Real.sqrt_sq ((D.data P).eta_pos _ hw.1 _ _ hw.2).le]
    ring
  obtain ⟨R⟩ := diff.coordinates
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩ :=
    diff.reconstruct R (correlationProcess (D.data P)) (progressive (D.data P)) (correlation_bound (D.data P)) hf
  have hc : relativeCompletedFiltration (L : Measure (Paths D.T)) (natural D L) = natural D L :=
    relativeCompletedFiltration_idempotent _ _
  have hn := W₀.positive_ae
  have aux {a : ℝ} (ha : a ≤ D.T) : volume.restrict (Ioc 0 a) ≤ (D.model P).clock :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha)) le_rfl
  refine ⟨⟨W,B,I,J,state_adapted (D.data P) L,W₀.path_integrability,hW,hB,?_,?_,?_,?_⟩⟩
  · apply martingale_completed hcorr hc
    · intro t
      have hw := (hW.stronglyAdapted t).measurable.mono ((natural D L).le t) le_rfl
      have hb := (hB.stronglyAdapted t).measurable.mono ((natural D L).le t) le_rfl
      exact (hw.mul hb).sub (planarPathCoefficientIntegral_measurable _ _ _ (D.data P).mrho _)
    intro t
    filter_upwards [hn] with z hz
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (aux t.2.2) hz] with s hs hpos
    let r := scalarTimeClamp D.T D.pos.le s
    change (D.data P).rho ((D.data P).anchored (r.val,z r)) = (D.data P).rho (s,z r)
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2.trans t.2.2⟩
    rw [(D.data P).anchored_eq (w := (r.val,z r)) (show (z r).2 ∈ (D.data P).I from hpos),he]
  · apply integral_version hI hc (along_measurable (D.data P) (Physical.entries_measurable D P h.p h.measurable 0).sqrt)
    filter_upwards [hn] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (aux le_rfl) hz] with s hs hpos
    let r := scalarTimeClamp D.T D.pos.le s
    change sqrt (Physical.price D h.p ((D.data P).anchored (r.val,z r))) = sqrt (Physical.price D h.p (s,z r))
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩
    rw [(D.data P).anchored_eq (w := (r.val,z r)) (show (z r).2 ∈ (D.data P).I from hpos),he]
  · apply integral_version hJ hc (along_measurable (D.data P) (D.data P).meta')
    filter_upwards [hn] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (aux le_rfl) hz] with s hs hpos
    let r := scalarTimeClamp D.T D.pos.le s
    change sqrt ((D.data P).eta ((D.data P).anchored (r.val,z r))^2) = (D.data P).eta (s,z r)
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩
    have hp : 0 ≤ (D.data P).eta (r.val,z r) := ((D.data P).eta_pos _ r.2 (z r).1 _ (show (z r).2 ∈ (D.data P).I from hpos)).le
    rw [(D.data P).anchored_eq (w := (r.val,z r)) (show (z r).2 ∈ (D.data P).I from hpos),Real.sqrt_sq hp,he]
  filter_upwards [hn,hE] with z hz he
  intro t
  have h₁ := ((he t).1.trans (h.band_compensated 0 t hz)).trans (h.price_compensated t z)
  have h₂ : J z t = (z t).2 - (z (origin D)).2 -
      planarPathCoefficientIntegral (D.data P).b D.T D.pos.le t.val z :=
    (he t).2.trans (h.band_compensated 1 t hz)
  constructor
  · erw [h₁]
    ring
  erw [h₂]
  ring

end PathLaw

end Limit

end Sequence

end
end LSV.Calibration.CIR
