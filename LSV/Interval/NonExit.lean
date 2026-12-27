/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PathBarrier

/-!
# A single full-measure set for the whole time interval

An exit at any time forces every plateau to be reached, whereas
the initial expectations are bounded independently of its height.
-/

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

def origin (d : Model) : Icc (0:ℝ) d.T := ⟨0,le_rfl,d.T_pos.le⟩

theorem nonexit_of_controlled
    (hμ : P.Initial μ)
    (hi : (L : Measure (Paths d.T)).map (fun z => z (origin d)) = (μ : Measure (ℝ × ℝ)))
    (hl : ∀ t : Icc (0:ℝ) d.T, ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I)
    (hc : ∀ J : FactorTest d, (∀ w ∈ d.domain, J.factorRate w ≤ P.C) → J.Controlled L P) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I := by
  let M := (∫ w, P.phi (0,w.2) ∂(μ : Measure (ℝ × ℝ))) + P.C*d.T
  apply ae_of_barriers (F := planarNaturalPathFiltration d.T) (origin d)
    (fun t => t.property.1) (fun t z => (z t).2 ∈ d.I) M
  intro a _
  obtain ⟨n,hn⟩ := exists_nat_gt a
  obtain ⟨J,hv,hr⟩ := P.primitive_profile n
  have hh := hc J (fun w hw => (hr w hw).trans_le (P.truncated_le n hw))
  refine ⟨_,FactorTest.barrier hh hv hl,fun z =>
    (J.obs_continuous z).add (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))),?_,?_⟩
  · have h₀ := (origin d).property
    let g := fun w : ℝ × ℝ => primitive n (P.phi (0,w.2))
    have hm : Measurable g :=
      (continuous_iff_continuousAt.mpr fun x =>
        (primitive_deriv n x).continuousAt).measurable.comp
          (P.mU.log.comp (measurable_const.prodMk measurable_snd))
    have he : J.adjusted P n (origin d) =ᵐ[(L : Measure (Paths d.T))]
        fun z => g (z (origin d)) + P.C*d.T := by
      filter_upwards [hl (origin d)] with z hz
      unfold FactorTest.adjusted FactorTest.obs
      rw [hv _ h₀ _ hz,← add_assoc,sub_add_cancel]
      simp only [origin,g,sub_zero]
    have hj : Integrable (fun z => g (z (origin d))) (L : Measure (Paths d.T)) := by
      have hh' := ((FactorTest.barrier hh hv hl).integrable (origin d)).congr he
      exact (hh'.sub (integrable_const (P.C*d.T))).congr
        (ae_of_all _ fun _ => add_sub_cancel_right _ _)
    rw [integral_congr_ae he,integral_add hj (integrable_const _),
      integral_const,probReal_univ,one_smul,
      ← integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval (origin d))
        hm.stronglyMeasurable,hi]
    exact add_le_add_left (P.initial_primitive_bound n hμ) _
  intro t z hz
  unfold FactorTest.adjusted FactorTest.obs
  rw [J.value.outside _ t.2 _ (fun he => hz (J.inside he)),zero_add]
  exact (hn.trans_le (plateau_lower n)).trans_le
    (le_add_of_nonneg_right (mul_nonneg P.C_pos.le (sub_nonneg.mpr t.2.2)))

end
end LSV.Interval
