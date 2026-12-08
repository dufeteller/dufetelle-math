import DufetelleMath.MathematicalFinance.SemiStaticHedge
import DufetelleMath.MathematicalFinance.MarketInformation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A complete put price curve identifies the price law, including masses at strikes. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace DufetelleMath.MathematicalFinance

private theorem put_difference_bounds (k x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ putPayoff (k + h) x - putPayoff k x ∧
      putPayoff (k + h) x - putPayoff k x ≤ h := by
  unfold putPayoff
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [le_max_left (k - x) (0 : ℝ)])
      (by linarith [le_max_right (k - x) (0 : ℝ)])

private noncomputable def putStep (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

/-- The right strike difference quotient of the puts converges in integral to
probability at or below the strike, including a possible atom at the strike. -/
theorem tendsto_integral_put_difference (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, (putPayoff (k + 1 / (n + 1 : ℝ)) x - putPayoff k x) /
      (1 / (n + 1 : ℝ)) ∂μ) atTop (𝓝 (μ.real (Iic k))) := by
  have hpos (n : ℕ) : 0 < putStep n := by unfold putStep; positivity
  have hstep : Tendsto putStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ x : ℝ, Tendsto (fun n => (putPayoff (k + putStep n) x - putPayoff k x) / putStep n)
      atTop (𝓝 ((Iic k).indicator (1 : ℝ → ℝ) x)) := by
    intro x
    by_cases hx : x ≤ k
    · rw [indicator_of_mem (show x ∈ Iic k from hx), Pi.one_apply]
      apply tendsto_const_nhds.congr
      intro n
      unfold putPayoff
      rw [max_eq_left (by linarith [hpos n] : 0 ≤ k + putStep n - x), max_eq_left (sub_nonneg.mpr hx)]
      rw [show k + putStep n - x - (k - x) = putStep n by ring, div_self (hpos n).ne']
    · rw [indicator_of_notMem (show x ∉ Iic k from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hstep.eventually (eventually_lt_nhds (sub_pos.mpr (lt_of_not_ge hx)))] with n hn
      unfold putPayoff
      rw [max_eq_right (by linarith : k + putStep n - x ≤ 0), max_eq_right (by linarith [lt_of_not_ge hx])]
      simp
  have hdc := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (F := fun n x => (putPayoff (k + putStep n) x - putPayoff k x) / putStep n)
    (fun n => by unfold putPayoff; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_const 1) (fun n => Filter.Eventually.of_forall fun x => by
      have hb := put_difference_bounds k x (hpos n).le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 (hpos n).le), div_le_iff₀ (hpos n), one_mul]
      exact hb.2) (Filter.Eventually.of_forall hlim)
  rwa [integral_indicator_one measurableSet_Iic] at hdc

private theorem put_integrable_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) (k : ℝ) : Integrable (putPayoff k) μ := by
  apply (integrable_const (max k 0)).mono'
  · unfold putPayoff
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [hn] with x hx
    unfold putPayoff
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl

/-- Two finite laws supported on the nonnegative half-line coincide if all their
nonnegative-strike put prices coincide. -/
theorem measure_eq_of_put_curve {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hput : ∀ k ≥ 0, (∫ x, putPayoff k x ∂μ) = ∫ x, putPayoff k x ∂ν) : μ = ν := by
  apply Measure.ext_of_Iic
  intro k
  by_cases hk : 0 ≤ k
  · have hquo n : (∫ x, (putPayoff (k + putStep n) x - putPayoff k x) / putStep n ∂μ) =
        ∫ x, (putPayoff (k + putStep n) x - putPayoff k x) / putStep n ∂ν := by
      have hs : 0 ≤ putStep n := by unfold putStep; positivity
      simp only [div_eq_mul_inv, integral_mul_const, integral_sub
        (put_integrable_nonneg μ hμ _) (put_integrable_nonneg μ hμ _), integral_sub
        (put_integrable_nonneg ν hν _) (put_integrable_nonneg ν hν _), hput _ hk, hput _ (add_nonneg hk hs)]
    have heq := tendsto_nhds_unique (tendsto_integral_put_difference μ k)
      ((tendsto_integral_put_difference ν k).congr fun n => (hquo n).symm)
    change (μ (Iic k)).toReal = (ν (Iic k)).toReal at heq
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top ν _)] using
      congrArg ENNReal.ofReal heq
  · have hzero (m : Measure ℝ) (hm : ∀ᵐ x ∂m, 0 ≤ x) : m (Iic k) = 0 := by
      have havoid : ∀ᵐ x ∂m, x ∉ Iic k := hm.mono fun _ hx hxk => hk (hx.trans hxk)
      simpa only [not_not, ofPred_mem_eq] using ae_iff.mp havoid
    rw [hzero μ hμ, hzero ν hν]

/-- Observing the full put curves at two fixings leaves exactly the pairs with
common marginal laws. The market restrictions are encoded by the type of models. -/
theorem pairDifferences_exact_put_curves {Model : Type*} (marginal : Model → Bool → Measure ℝ)
    (hfinite : ∀ m i, IsFiniteMeasure (marginal m i))
    (hn : ∀ m i, ∀ᵐ x ∂marginal m i, 0 ≤ x) (price : Model → ℝ) :
    MarketInformation.pairDifferences (Set.univ : Set (Bool × ℝ≥0)) (fun _ => 0)
        (fun m ik => ∫ x, putPayoff (ik.2 : ℝ) x ∂marginal m ik.1) price =
      {d | ∃ m n, (∀ i, marginal m i = marginal n i) ∧ price m - price n = d} := by
  ext d
  constructor
  · rintro ⟨m, n, h, hd⟩
    refine ⟨m, n, ?_, hd⟩
    intro i
    apply @measure_eq_of_put_curve _ _ (hfinite m i) (hfinite n i) (hn m i) (hn n i)
    intro k hk
    have hb := h (i, ⟨k, hk⟩) (Set.mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
  · rintro ⟨m, n, h, hd⟩
    refine ⟨m, n, ?_, hd⟩
    rintro ⟨i, k⟩ _
    simp [h i]

/-- The worst post-observation diameter after exact quotes for all puts is the
same-marginal supremum of V13, equation (16). -/
theorem worstDiameter_exact_put_curves {Model : Type*} (marginal : Model → Bool → Measure ℝ)
    (hfinite : ∀ m i, IsFiniteMeasure (marginal m i))
    (hn : ∀ m i, ∀ᵐ x ∂marginal m i, 0 ≤ x) (price : Model → ℝ) :
    MarketInformation.worstDiameter (Set.univ : Set (Bool × ℝ≥0)) (fun _ => 0)
        (fun m ik => ∫ x, putPayoff (ik.2 : ℝ) x ∂marginal m ik.1) price =
      sSup {d | ∃ m n, (∀ i, marginal m i = marginal n i) ∧ price m - price n = d} := by
  rw [MarketInformation.worstDiameter, pairDifferences_exact_put_curves marginal hfinite hn]

/-- For a feasible market with bounded prices, the same-marginal supremum is
the largest conditional diameter over compatible exact put curves. -/
theorem sameMarginalDiameter_eq_supremum_exact_quotes {Model : Type*} [Nonempty Model]
    (marginal : Model → Bool → Measure ℝ) (hfinite : ∀ m i, IsFiniteMeasure (marginal m i))
    (hn : ∀ m i, ∀ᵐ x ∂marginal m i, 0 ≤ x) (price : Model → ℝ)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    sSup {d | ∃ m n, (∀ i, marginal m i = marginal n i) ∧ price m - price n = d} =
      sSup {d : ℝ | ∃ reply,
        let S := MarketInformation.prices (Set.univ : Set (Bool × ℝ≥0)) (fun _ => 0)
          (fun m ik => ∫ x, putPayoff (ik.2 : ℝ) x ∂marginal m ik.1) price reply
        S.Nonempty ∧ sSup S - sInf S = d} := by
  rw [← worstDiameter_exact_put_curves marginal hfinite hn]
  exact MarketInformation.worstDiameter_eq_supremum_boxes _ _ _ _ (fun _ _ => le_rfl) hu hl

end DufetelleMath.MathematicalFinance
