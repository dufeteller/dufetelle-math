import Examples.ArchivedSPXRibbons.Common

/-! Common-marginal autocall pairs can be compared on the joint price space. -/

open Set MeasureTheory

namespace DufetelleMath.Examples.ArchivedSPXPrimal

open MathematicalFinance Optimization

namespace FixingLaw

variable {first last : Fixing} {Ω : Type*} [MeasurableSpace Ω] (a : FixingLaw first last Ω)

/-- The two prices map an arbitrary probabilistic realization to the same canonical space. -/
def jointPrices (ω : Ω) : ℝ × ℝ := (a.initial ω, a.terminal ω)

@[fun_prop] theorem measurable_jointPrices : Measurable a.jointPrices :=
  a.initial_measurable.prodMk a.terminal_measurable

private theorem canonical_integrable_fst : Integrable Prod.fst (a.law.map a.jointPrices) :=
  (integrable_map_measure measurable_fst.aestronglyMeasurable a.measurable_jointPrices.aemeasurable).mpr
    a.initial_integrable

private theorem canonical_integrable_snd : Integrable Prod.snd (a.law.map a.jointPrices) :=
  (integrable_map_measure measurable_snd.aestronglyMeasurable a.measurable_jointPrices.aemeasurable).mpr
    a.terminal_integrable

private theorem canonical_conditionalMean :
    (a.law.map a.jointPrices)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[a.law.map a.jointPrices]
      Prod.fst := by
  let _ : IsProbabilityMeasure a.law := a.probability
  let _ : IsProbabilityMeasure (a.law.map a.jointPrices) :=
    Measure.isProbabilityMeasure_map_iff a.measurable_jointPrices.aemeasurable |>.mpr a.probability
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le a.canonical_integrable_snd
    (fun s _ _ => a.canonical_integrable_fst.integrableOn) ?_
    (comap_measurable Prod.fst).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨u, hu, rfl⟩ := hs
  have hU : MeasurableSet (a.initial ⁻¹' u) := a.initial_measurable hu
  have hsub : MeasurableSet[MeasurableSpace.comap a.initial inferInstance] (a.initial ⁻¹' u) :=
    ⟨u, hu, rfl⟩
  rw [setIntegral_map (measurable_fst hu) measurable_fst.aestronglyMeasurable a.measurable_jointPrices.aemeasurable,
    setIntegral_map (measurable_fst hu) measurable_snd.aestronglyMeasurable a.measurable_jointPrices.aemeasurable]
  change ∫ ω in a.initial ⁻¹' u, a.initial ω ∂a.law = ∫ ω in a.initial ⁻¹' u, a.terminal ω ∂a.law
  exact (setIntegral_congr_ae hU (a.conditional_mean.mono fun _ hw _ => hw.symm)).trans
    (setIntegral_condExp a.initial_measurable.comap_le a.terminal_integrable hsub)

/-- All market constraints transfer to the pushforward on the two physical prices. -/
noncomputable def canonical : FixingLaw first last (ℝ × ℝ) where
  law := a.law.map a.jointPrices
  probability := Measure.isProbabilityMeasure_map_iff a.measurable_jointPrices.aemeasurable |>.mpr a.probability
  initial := Prod.fst
  terminal := Prod.snd
  initial_measurable := measurable_fst
  terminal_measurable := measurable_snd
  initial_integrable := a.canonical_integrable_fst
  terminal_integrable := a.canonical_integrable_snd
  initial_nonnegative := (ae_map_iff a.measurable_jointPrices.aemeasurable
    (p := fun p : ℝ × ℝ => 0 ≤ p.1) (measurableSet_le measurable_const measurable_fst)).mpr a.initial_nonnegative
  terminal_nonnegative := (ae_map_iff a.measurable_jointPrices.aemeasurable
    (p := fun p : ℝ × ℝ => 0 ≤ p.2) (measurableSet_le measurable_const measurable_snd)).mpr a.terminal_nonnegative
  terminal_mean := (integral_map a.measurable_jointPrices.aemeasurable measurable_snd.aestronglyMeasurable).trans
    a.terminal_mean
  conditional_mean := a.canonical_conditionalMean
  put_quotes q := by
    have h : Measurable (fun z : ℝ × ℝ => quotedPut first last q z.1 z.2) := by
      cases q <;> unfold quotedPut putPayoff <;> fun_prop
    rw [integral_map a.measurable_jointPrices.aemeasurable h.aestronglyMeasurable]
    exact a.put_quotes q

@[simp] theorem canonical_initial_marginal : a.canonical.law.map a.canonical.initial = a.law.map a.initial :=
  Measure.map_map measurable_fst a.measurable_jointPrices

@[simp] theorem canonical_terminal_marginal : a.canonical.law.map a.canonical.terminal = a.law.map a.terminal :=
  Measure.map_map measurable_snd a.measurable_jointPrices

/-- Canonicalization preserves the price of every finite threshold payoff. -/
@[simp] theorem canonical_price (p : ThresholdPayoff) : a.canonical.price p = a.price p := by
  let _ : IsProbabilityMeasure a.canonical.law := a.canonical.probability
  have hp := ThresholdPayoff.integrable_value a.canonical.initial_measurable a.canonical.terminal_measurable
    a.canonical.terminal_integrable p
  exact integral_map a.measurable_jointPrices.aemeasurable hp.aestronglyMeasurable

end FixingLaw

namespace Coupon

/-- Two laws on independent realizations still contribute a single affine witness
to the same supremum, with both physical prices unchanged. -/
noncomputable def Pair.ofCanonical {first last : Fixing} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (high : FixingLaw first last Ω) (low : FixingLaw first last Ξ)
    (h₀ : high.law.map high.initial = low.law.map low.initial)
    (h₁ : high.law.map high.terminal = low.law.map low.terminal) : Pair first last where
  Ω := ℝ × ℝ
  measurableSpace := inferInstance
  high := high.canonical
  low := low.canonical
  same := ⟨by simpa using h₀, by simpa using h₁⟩

@[simp] theorem Pair.ofCanonical_line {first last : Fixing} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (high : FixingLaw first last Ω) (low : FixingLaw first last Ξ) (h₀ h₁) :
    (Pair.ofCanonical high low h₀ h₁).line =
      ⟨high.price (exposure first last) - low.price (exposure first last),
        high.price (contract first last 0) - low.price (contract first last 0)⟩ := by
  change (⟨high.canonical.price (exposure first last) - low.canonical.price (exposure first last),
    high.canonical.price (contract first last 0) - low.canonical.price (contract first last 0)⟩ : AffineLine ℝ) = _
  rw [high.canonical_price, low.canonical_price, high.canonical_price, low.canonical_price]

end Coupon

end DufetelleMath.Examples.ArchivedSPXPrimal
