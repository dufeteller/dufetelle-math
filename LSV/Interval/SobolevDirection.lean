/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.RootIdentities
import LSV.Interval.MixedDerivative

/-!
# Weak derivatives of the limit in one coordinate

The strong limit and its representative have already been selected.
Only derivative fields, not the limiting density, are selected here.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

variable {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {σ : ℕ → ℕ}

/-- The two derivatives are associated by the inverse chain rule. -/
def DirectionalRegularity (κ : Measure ℝ) (f : Point → ℝ) (r : ℝ) (v : ℝ × ℝ) : Prop :=
  ∃ G D : Point → ℝ,
    Measurable G ∧ Measurable D ∧ (∀ w, D w = r * (f w ^ (1/r)) ^ (r-1) * G w) ∧
    MemLp G (ENNReal.ofReal r) (κ.prod volume) ∧ Integrable D (κ.prod volume) ∧
    MemLp (fun t => ∫ z, |D (t,z)|) (ENNReal.ofReal r) κ ∧
    ∀ᵐ t ∂κ,
      HasWeakDirectionalDerivative (fun z => f (t,z)^(1/r)) (fun z => G (t,z)) v ∧
      Integrable (fun z => f (t,z)) volume ∧ Integrable (fun z => D (t,z)) volume ∧
      HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => D (t,z)) v

theorem Approximation.limit_direction (Z : ScalarRealization H μ)
    (S : Approximation P μ Z.Q φ L) (hu : S.Direction Z.density v u)
    (hr : 1 < r) (hδ : 0 < δ) (hb : S.ScoreBudget Z.density r)
    (hσ : StrictMono σ) (hl : DensityLimit P (fun n => S.density Z.density (σ n)) p)
    (hc : InteriorEquation P μ Z.Q p C) :
    DirectionalRegularity (d.late δ) (d.extended p) r v := by
  obtain ⟨E,hE,hg,hgi,ht⟩ := S.direction_budget Z hu hr hδ hb
  obtain ⟨hp,hn,hs⟩ := hl.strong_late hδ
  have hp0 := d.extended_nonnegative hc.nonnegative
  obtain ⟨_,_,G,hG,hGr,hGi,_,hw,hD,hd,_⟩ :=
    spaceTime_density_root_and_raw_gradient_limit (d.late δ)
      (fun n => d.extended (S.density Z.density (σ n))) (d.extended p) hn hp
      (fun n => ae_of_all _ (d.extended_nonnegative (S.nonnegative Z.density (σ n))))
      (ae_of_all _ hp0) hs r hr v (fun n => S.rootField Z.density u r (σ n))
      (fun n => hg (σ n)) E hE (fun n => hgi (σ n))
      (fun ψ => hσ.tendsto_atTop.eventually (ht ψ))
  have hm := d.extended_measurable hc.measurable
  refine ⟨G,fun w => r * (d.extended p w ^ (1/r)) ^ (r-1) * G w,hG,
    (measurable_const.mul ((hm.pow_const (1/r)).pow_const (r-1))).mul hG,
    fun _ => rfl,hGr,hD,mixed_derivative hr hp hp0 (hc.late_mass hδ) hGi hD,?_⟩
  exact hw.and hd

end
end LSV.Interval
