/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.StochasticEquation

/-!
# Brownian realization on the same selected physical law

The anchor is used to normalize the local martingales on the full
canonical space. Non-exit allows us to remove it from both stochastic
integrals, both drifts and the compensator of the Brownian product.
-/

open ProbabilityTheory
open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

namespace InteriorEquation.PathLaw
variable {h : InteriorEquation P μ Q p C} (H : h.PathLaw L)

def correlationProcess (d : Model) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :=
  d.rho (d.anchored (t,z t))

theorem progressive (d : Model) :
    IsStronglyProgressive (planarNaturalPathFiltration d.T) (correlationProcess d) :=
  planarPathCoefficient_progressive d.T _ (d.mrho.comp d.anchored_measurable)

theorem correlation_bound (d : Model) (t : Icc (0:ℝ) d.T) (z : Paths d.T) :
    |correlationProcess d t z| ≤ 1 := by
  have hw := d.anchored_mem (w := (t.val,z t)) t.property
  exact (d.correlation _ hw.1 _ _ hw.2).trans d.rho_lt.le

include H

theorem path_integrability :
    ∀ᵐ z ∂(L : Measure (Paths d.T)),
      IntegrableOn (fun s => along d (d.variance p) s z) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => along d d.b s z) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => (along d d.eta s z)^2) (Ioc 0 d.T) := by
  obtain ⟨hv,hb,he,_⟩ := h.coefficients
  have aux {g : Point → ℝ} (hm : Measurable g) (hi : Integrable g (d.occupation p)) :
      ∀ᵐ z ∂(L : Measure (Paths d.T)), IntegrableOn (fun s => along d g s z) (Ioc 0 d.T) :=
    (H.pull_integrable hm hi).prod_left_ae.mono fun _ hz => hz.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact (aux (d.entries_measurable p h.measurable 0) hv).and
    ((aux d.mb hb).and (aux (d.meta'.pow_const (2:ℕ)) he))

set_option maxHeartbeats 1600000 in
theorem sde [IsFiniteMeasure (d.occupation p)] (A : Target d) (hμ : P.Initial μ) :
    Nonempty (WeakSDE d p L) := by
  let : Fact ((0:ℝ) ≤ (pathHorizon d.T).T) := ⟨d.T_pos.le⟩
  let D := H.diffusion A hμ
  have hf (t : Icc (0:ℝ) d.T) (z : Paths d.T) : D.density 1 t z =
      correlationProcess d t z * sqrt (D.density 0 t z) * sqrt (D.density 2 t z) := by
    let w := d.anchored (t.val,z t)
    have hw : w ∈ d.domain := d.anchored_mem (w := (t.val,z t)) t.property
    change d.rho w * d.eta w * sqrt (d.variance p w) =
      d.rho w * sqrt (d.variance p w) * sqrt (d.eta w ^ 2)
    rw [Real.sqrt_sq (d.eta_pos _ hw.1 _ _ hw.2).le]
    ring
  obtain ⟨R⟩ := D.coordinates
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩ :=
    D.reconstruct R (correlationProcess d) (progressive d) (correlation_bound d) hf
  have hc : relativeCompletedFiltration (L : Measure (Paths d.T)) (natural d L) = natural d L :=
    relativeCompletedFiltration_idempotent _ _
  have hn := H.nonexit hμ
  refine ⟨⟨W,B,I,J,state_adapted d L,H.path_integrability,hW,hB,?_,?_,?_,?_⟩⟩
  · apply martingale_completed hcorr hc
    · intro t
      have hw := (hW.stronglyAdapted t).measurable.mono ((natural d L).le t) le_rfl
      have hb := (hB.stronglyAdapted t).measurable.mono ((natural d L).le t) le_rfl
      exact (hw.mul hb).sub (planarPathCoefficientIntegral_measurable _ _ _ d.mrho _)
    intro t
    filter_upwards [hn] with z hz
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let r := scalarTimeClamp d.T d.T_pos.le s
    change d.rho (d.anchored (r.val,z r)) = d.rho (s,z r)
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2.trans t.2.2⟩
    rw [d.anchored_eq (hz r),he]
  · apply integral_version hI hc (along_measurable d (d.entries_measurable p h.measurable 0).sqrt)
    filter_upwards [hn] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let r := scalarTimeClamp d.T d.T_pos.le s
    change sqrt (d.variance p (d.anchored (r.val,z r))) = sqrt (d.variance p (s,z r))
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩
    rw [d.anchored_eq (hz r),he]
  · apply integral_version hJ hc (along_measurable d d.meta')
    filter_upwards [hn] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let r := scalarTimeClamp d.T d.T_pos.le s
    change sqrt (d.eta (d.anchored (r.val,z r))^2) = d.eta (s,z r)
    have he : r.val = s := scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩
    have hp : 0 ≤ d.eta (r.val,z r) := (d.eta_pos _ r.2 (z r).1 _ (hz r)).le
    rw [d.anchored_eq (hz r),Real.sqrt_sq hp,he]
  filter_upwards [hn,hE] with z hz he
  intro t
  have h₁ := ((he t).1.trans (h.band_compensated 0 t hz)).trans (h.price_compensated t z)
  have h₂ : J z t = (z t).2 - (z (origin d)).2 -
      planarPathCoefficientIntegral d.b d.T d.T_pos.le t.val z :=
    (he t).2.trans (h.band_compensated 1 t hz)
  constructor
  · erw [h₁]
    ring
  erw [h₂]
  ring

end InteriorEquation.PathLaw
end
end LSV.Interval
