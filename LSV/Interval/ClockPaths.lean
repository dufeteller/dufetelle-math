/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ClockIntegral
import LSV.PlanarNaturalPathFiltration
import Mathlib.Probability.Martingale.Basic

/-!
# Returning a planar path law to physical time

The stopped path commutes with precomposition by the clock.
Past events therefore pull back to past events, which suffices
for transferring martingales by the set-integral characterization.
-/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
namespace LSV.Interval.Clock
noncomputable section

abbrev Paths (T : ℝ) := C(Icc (0:ℝ) T,ℝ × ℝ)

variable (c : Clock) (T : ℝ)

theorem forward_mem (t : Icc (0:ℝ) T) : c.change t ∈ Icc 0 (c.change T) :=
  ⟨by simpa only [c.change_zero] using c.change.monotone t.2.1,c.change.monotone t.2.2⟩

def forward : C(Icc (0:ℝ) T,Icc (0:ℝ) (c.change T)) where
  toFun t := ⟨c.change t,c.forward_mem T t⟩
  continuous_toFun := by fun_prop

theorem forward_mono : Monotone (c.forward T) :=
  fun _ _ h => c.change.monotone h

def pull (z : Paths (c.change T)) : Paths T := z.comp (c.forward T)

theorem pull_continuous : Continuous (c.pull T) :=
  ContinuousMap.continuous_precomp _

theorem pull_past (s : Icc (0:ℝ) T) :
    Measurable[planarNaturalPathFiltration (c.change T) (c.forward T s),
      planarNaturalPathFiltration T s] (c.pull T) := by
  rw [measurable_iff_comap_le,planarNaturalPathFiltration_eq_comap,
    planarNaturalPathFiltration_eq_comap,MeasurableSpace.comap_comp]
  apply MeasurableSpace.comap_le_comap_of_eq_comp (c.pull T) (c.pull_continuous T).measurable
  funext z
  apply ContinuousMap.ext
  intro u
  change z (c.forward T (min u s)) = z (min (c.forward T u) (c.forward T s))
  rw [(c.forward_mono T).map_min]

theorem martingale (P : ProbabilityMeasure (Paths (c.change T)))
    {N : Icc (0:ℝ) (c.change T) → Paths (c.change T) → ℝ}
    {M : Icc (0:ℝ) T → Paths T → ℝ}
    (hN : Martingale N (planarNaturalPathFiltration (c.change T)) (P : Measure _))
    (hM : ∀ t, Measurable (M t)) (hpast : ∀ t, PlanarPathPast t.val (M t))
    (he : ∀ t z, M t (c.pull T z) = N (c.forward T t) z) :
    Martingale M (planarNaturalPathFiltration T) ((P.map (c.pull T)) : Measure _) := by
  have ha := fun t => planarPathPast_stronglyMeasurable_of_measurable t _ (hM t) (hpast t)
  have hc := (c.pull_continuous T).measurable
  rw [ProbabilityMeasure.toMeasure_map]
  have hi (t) : Integrable (M t) ((P : Measure _).map (c.pull T)) := by
    rw [integrable_map_measure (hM t).aestronglyMeasurable hc.aemeasurable,
      show M t ∘ c.pull T = N (c.forward T t) from funext (he t)]
    exact hN.integrable _
  refine ⟨ha,fun s t hst => EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq ((planarNaturalPathFiltration T).le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) _ (ha s).aestronglyMeasurable
  intro B hB _
  have hb := (planarNaturalPathFiltration T).le s B hB
  rw [setIntegral_map hb (hM s).aestronglyMeasurable hc.aemeasurable,
    setIntegral_map hb (hM t).aestronglyMeasurable hc.aemeasurable]
  simp only [he]
  exact hN.setIntegral_eq (c.forward_mono T hst) (c.pull_past T s hB)

end
end LSV.Interval.Clock
