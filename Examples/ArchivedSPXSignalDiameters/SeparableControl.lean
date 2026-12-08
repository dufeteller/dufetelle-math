import Examples.ArchivedSPXSignalDiameters.Common

/-! The separable control contract of V13 and its exact zero dependence diameter. -/

open Set MeasureTheory

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information

open MathematicalFinance

/-- The original control: a first-date cash digital plus a second-date capped affine payoff. -/
def separableControl (first last : Fixing) : ThresholdPayoff :=
  let k := 3960 / last.forward
  let terminal (bonus : ℚ) := ThresholdPayoff.terminalAtLeast k
    (.affine (last.discount * (1 - k / 2) + bonus) (last.discount / 2))
    (.affine (last.discount + bonus) 0)
  .initialAtLeast (4400 / first.forward) (terminal 0) (terminal (first.discount / 25))

private noncomputable def controlInitial (first : Fixing) (x : ℝ) : ℝ :=
  if ((4400 / first.forward : ℚ) : ℝ) ≤ x then (first.discount : ℝ) / 25 else 0

private noncomputable def controlTerminal (last : Fixing) (y : ℝ) : ℝ :=
  (last.discount : ℝ) * (1 - putPayoff ((3960 / last.forward : ℚ) : ℝ) y / 2)

/-- The auxiliary payoff is separable, including at the two inclusive strikes. -/
theorem separableControl_value (first last : Fixing) (x y : ℝ) :
    (separableControl first last).value x y = controlInitial first x + controlTerminal last y := by
  by_cases hx : ((4400 / first.forward : ℚ) : ℝ) ≤ x <;>
    by_cases hy : ((3960 / last.forward : ℚ) : ℝ) ≤ y
  all_goals
    simp only [separableControl, ThresholdPayoff.value, controlInitial, controlTerminal, putPayoff,
      hx, hy, ite_true, ite_false]
    first | rw [max_eq_right (sub_nonpos.mpr hy)] | rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hy))]
    push_cast
    ring

/-- The price of the separable control on a physical model. -/
noncomputable def Model.controlPrice {first last : Fixing} (m : Model first last) : ℝ :=
  m.canonical.price (separableControl first last)

/-- Both marginal laws determine the price of the control. -/
theorem Model.controlPrice_eq {first last : Fixing} {p q : Model first last}
    (h : p.SameMarginals q) : p.controlPrice = q.controlPrice := by
  have hf : Measurable (controlInitial first) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  have hg : Measurable (controlTerminal last) := by unfold controlTerminal putPayoff; fun_prop
  have he (m : Model first last) : m.controlPrice =
      (∫ x, controlInitial first x ∂m.canonical.law.map m.canonical.initial) +
        ∫ y, controlTerminal last y ∂m.canonical.law.map m.canonical.terminal := by
    let a := m.canonical
    let _ : IsProbabilityMeasure a.law := a.probability
    have hi : Integrable (fun ω => controlInitial first (a.initial ω)) a.law := by
      refine (integrable_const |(first.discount : ℝ) / 25|).mono'
        (hf.comp a.initial_measurable).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω => by
        by_cases hx : ((4400 / first.forward : ℚ) : ℝ) ≤ a.initial ω <;>
          simp only [controlInitial, hx, ite_true, ite_false, Real.norm_eq_abs, abs_zero, le_refl, abs_nonneg]
    have hp : Integrable (fun ω => putPayoff ((3960 / last.forward : ℚ) : ℝ) (a.terminal ω)) a.law :=
      ((integrable_const _).sub a.terminal_integrable).sup (integrable_const 0)
    have hj : Integrable (fun ω => controlTerminal last (a.terminal ω)) a.law := by
      simpa only [controlTerminal, Pi.sub_apply, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹] using
        ((integrable_const 1).sub (hp.const_mul (2 : ℝ)⁻¹)).const_mul (last.discount : ℝ)
    unfold Model.controlPrice FixingLaw.price
    simp_rw [separableControl_value]
    rw [integral_add hi hj, integral_map a.initial_measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map a.terminal_measurable.aemeasurable hg.aestronglyMeasurable]
  rw [he p, he q, h.1, h.2]

/-- Every feasible control market has dependence diameter exactly zero. -/
theorem separableControl_dependenceDiameter_zero {first last : Fixing} (m : Model first last) :
    sSup {d : ℝ | ∃ p q : Model first last, p.SameMarginals q ∧ p.controlPrice - q.controlPrice = d} = 0 := by
  suffices he : {d : ℝ | ∃ p q : Model first last, p.SameMarginals q ∧ p.controlPrice - q.controlPrice = d} =
      ({0} : Set ℝ) by rw [he, csSup_singleton]
  ext d
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨p, q, h, rfl⟩
    rw [Model.controlPrice_eq h, sub_self]
  · rintro rfl
    exact ⟨m, m, ⟨rfl, rfl⟩, sub_self _⟩

end DufetelleMath.Examples.ArchivedSPXPrimal.Information
