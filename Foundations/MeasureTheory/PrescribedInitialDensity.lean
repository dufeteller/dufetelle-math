/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.PrescribedSignedHistory

/-! Recover kernel consistency and the initial signed history from the prescribed density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
  {μ : Measure E} {ν : ι → Measure E} {Q : ι → Measure E} {P : Measure (ι → E)}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ι → ι → Kernel E E}

open DufetelleMath.Analysis

local notation "H" => (Lp ℝ 2 μ)

/-- Consistency of prescribed marginals follows from the one-step
probability law, including the diagonal, and the initial density. -/
theorem IsL2KernelFlow.consistent_of_initial_density (hk : IsL2KernelFlow Q F K)
    (hl : HasTransitionLaw ν K P) {a : ι} (ha : ∀ t, a ≤ t)
    {e : H} (he : ∀ᵐ z ∂μ, 0 ≤ e z)
    (h₀ : ν a = (Q a).withDensity (fun z => ENNReal.ofReal (e z))) :
    IsConsistentTransitionFamily ν K ∧ ∀ t, ν t ≪ Q t := by
  have hm (s t : ι) (hst : s ≤ t) : K s t ∘ₘ ν s = ν t := by
    rcases hst.eq_or_lt with rfl|hs
    · rw [hk.diagonal,Measure.id_comp]
    have h := hl.transition hs (A:=Set.univ) MeasurableSet.univ
    simpa [hl.marginal] using h.symm
  have hc (t : ι) : ν t ≪ Q t := by
    rw [← hm a t (ha t),h₀,hk.transport a t (ha t) e he]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨⟨hk.markov,hm,fun s t u hst htu =>
    (hc s).ae_eq (hk.compose s t u hst htu)⟩,hc⟩

omit [LinearOrder ι] in
theorem representsSignedHistory_initial_density {a : ι} (hac : Q a ≪ μ)
    {e : H} (he : ∀ᵐ z ∂μ, 0 ≤ e z)
    (h₀ : P.map (fun ω => ω a) = (Q a).withDensity (fun z => ENNReal.ofReal (e z))) :
    RepresentsSignedHistory P Q a (fun _ => 1) e := by
  intro f hf _ _
  simp only [one_mul]
  have hi := integral_map (μ := P) (measurable_pi_apply a).aemeasurable hf.aestronglyMeasurable
  rw [h₀,integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable e).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  refine hi.symm.trans (integral_congr_ae ?_)
  filter_upwards [he.filter_mono hac.ae_le] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

end DufetelleMath.MeasureTheory
