/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Occupation

/-!
# Physical curves independent of the method of approximation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}


/-- Only the scalar price law and its density are fixed here. -/
structure Reference (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) where
  Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P))
  equation : V5.PriceEquation D.a D.T Z.Q
  q : LSV.Interval.PriceDensity D.T Z.Q

/-- The superposition and comparison arguments use the selected curve independently of
a specific approximation by finite-dimensional moment solutions. -/
structure Reference.Curve (F : Reference D P μ) where
  ν : ℝ → ProbabilityMeasure (ℝ × ℝ)
  p : Cylinder → ℝ
  continuous : ContinuousOn ν (Icc 0 D.T)
  start : ν 0 = μ
  lives : ∀ t, ∀ᵐ z ∂(ν t : Measure (ℝ × ℝ)), 0 ≤ z.2
  price : ∀ t ∈ Icc 0 D.T, (ν t).map Prod.fst = F.Z.Q t
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  density : Integrable p (D.model P).cylinder
  weighted_density : Integrable (fun z => z.2*p z) (D.model P).cylinder
  marginal_eq : Physical.marginal p =ᵐ[(D.model P).base] F.q.q
  slices : ∀ᵐ t ∂(D.model P).clock, (ν t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw p t

namespace Reference.Curve
variable {F : Reference D P μ} (h : F.Curve)

def Balanced : Prop :=
  ∀ (f : smoothCompactTests) (t : ℝ), t ∈ Icc 0 D.T →
    V5.Tests.value f (h.ν t) = (D.data P).rhs μ h.p f t

theorem limit_nonnegative : ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ h.p z :=
  ae_of_all _ h.nonnegative

open Physical
open Sequence.Limit (dates)

theorem identify :
    (∀ᵐ z ∂(D.model P).base, mean h.p z = first h.p z / F.q.q z) ∧
    ((fun z => z.2*h.p z / mean h.p z.1) =ᵐ[(D.model P).cylinder] tilted h.p) := by
  obtain ⟨hm,hf⟩ := completedConditionalMoment_ae_identification h.p Prod.snd h.measurable
    measurable_snd h.density h.limit_nonnegative
    ((D.model P).ae_domain.mono fun _ hz _ => hz.2) h.weighted_density
  refine ⟨?_,hf⟩
  filter_upwards [hm,h.marginal_eq,dates D P] with z hz hq ht
  have hp : 0 < F.q.q z := F.q.positive _ ht _
  rw [← hq] at hp ⊢
  exact hz hp.ne'


theorem calibrated :
    Integrable ((D.data P).calibrated h.p) (D.model P).cylinder ∧
    ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ (D.data P).calibrated h.p z := by
  let a := (D.data P).scale.c (0,0)
  have he : Integrable (fun z => (D.data P).normalized (point z) * h.p z) (D.model P).cylinder := by
    refine (h.weighted_density.div_const a).congr (ae_of_all _ fun z => ?_)
    change z.2*h.p z/a = z.2/a*h.p z
    ring
  have hh := (D.data P).calibrated_mass h.density h.limit_nonnegative he
  exact ⟨hh.1,hh.2.2.1⟩

end Reference.Curve

end
end LSV.Calibration.CIR
