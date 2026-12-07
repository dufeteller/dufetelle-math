import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Rat.BigOperators

/-!
# Finite rational laws

The arithmetic representation is a function on a finite sample space.
A normalization certificate turns it into a Mathlib probability measure,
whose expectations are the weighted finite sums computed by the verifier.
-/

open scoped BigOperators

namespace DufetelleMath.Probability

open MeasureTheory

variable {Ω : Type*} [Fintype Ω]

/-- A mass function is nonnegative and has total mass one. -/
def IsRationalLaw (mass : Ω → ℚ) : Prop :=
  (∀ ω, 0 ≤ mass ω) ∧ (∑ ω, mass ω) = 1

/-- Test the finite-law conditions by exact rational arithmetic. -/
def verifyRationalLaw (mass : Ω → ℚ) : Bool :=
  decide ((∀ ω, 0 ≤ mass ω) ∧ (∑ ω, mass ω) = 1)

@[simp] theorem verifyRationalLaw_eq_true (mass : Ω → ℚ) :
    verifyRationalLaw mass = true ↔ IsRationalLaw mass := by
  simp [verifyRationalLaw, IsRationalLaw]

/-- The probability mass function represented by normalized rational masses. -/
noncomputable def IsRationalLaw.toPMF {mass : Ω → ℚ} (h : IsRationalLaw mass) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (mass ω : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => by exact_mod_cast h.1 ω]
    have hsum : (∑ ω, (mass ω : ℝ)) = 1 := by exact_mod_cast h.2
    rw [hsum, ENNReal.ofReal_one])

@[simp] theorem IsRationalLaw.toPMF_apply {mass : Ω → ℚ} (h : IsRationalLaw mass) (ω : Ω) :
    h.toPMF ω = ENNReal.ofReal (mass ω : ℝ) := rfl

/-- Sum the masses of all points with the same image, including collisions. -/
def mapRationalMass {S : Type*} [DecidableEq S] (mass : Ω → ℚ) (f : Ω → S) (s : S) : ℚ :=
  ∑ ω with f ω = s, mass ω

theorem IsRationalLaw.mapMass {S : Type*} [Fintype S] [DecidableEq S] {mass : Ω → ℚ}
    (h : IsRationalLaw mass) (f : Ω → S) : IsRationalLaw (mapRationalMass mass f) := by
  refine ⟨fun s => Finset.sum_nonneg fun ω _ => h.1 ω, ?_⟩
  simpa [mapRationalMass, Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ f mass]
    using h.2

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The probability measure represented by normalized rational masses. -/
noncomputable def IsRationalLaw.toMeasure {mass : Ω → ℚ} (h : IsRationalLaw mass) : Measure Ω :=
  h.toPMF.toMeasure

instance {mass : Ω → ℚ} (h : IsRationalLaw mass) : IsProbabilityMeasure h.toMeasure :=
  inferInstanceAs (IsProbabilityMeasure h.toPMF.toMeasure)

/-- The weighted sum is the actual expectation under the finite probability measure. -/
theorem IsRationalLaw.integral_eq_sum {mass : Ω → ℚ} (h : IsRationalLaw mass) (f : Ω → ℝ) :
    ∫ ω, f ω ∂h.toMeasure = ∑ ω, (mass ω : ℝ) * f ω := by
  rw [IsRationalLaw.toMeasure, PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hnonnegative : (0 : ℝ) ≤ (mass ω : ℝ) := by exact_mod_cast h.1 ω
  rw [h.toPMF_apply, ENNReal.toReal_ofReal hnonnegative, smul_eq_mul]

/-- An accepted rational expectation computes the corresponding real integral. -/
theorem IsRationalLaw.integral_rat_eq_cast {mass : Ω → ℚ} (h : IsRationalLaw mass) (f : Ω → ℚ) :
    ∫ ω, (f ω : ℝ) ∂h.toMeasure = ((∑ ω, mass ω * f ω : ℚ) : ℝ) := by
  rw [h.integral_eq_sum]
  push_cast
  rfl

/-- Aggregating mass by equal images gives the actual pushforward probability measure. -/
theorem IsRationalLaw.map_toMeasure {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {mass : Ω → ℚ}
    (h : IsRationalLaw mass) (f : Ω → S) :
    h.toMeasure.map f = (h.mapMass f).toMeasure := by
  rw [IsRationalLaw.toMeasure, PMF.toMeasure_map f h.toPMF (measurable_of_finite f)]
  congr 1
  apply PMF.ext
  intro s
  rw [(h.mapMass f).toPMF_apply]
  unfold IsRationalLaw.toPMF
  rw [PMF.map_ofFintype, PMF.ofFintype_apply, mapRationalMass]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => by exact_mod_cast h.1 ω]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases he : f ω = s <;> simp [he]

omit [MeasurableSingletonClass Ω] in
theorem IsRationalLaw.toMeasure_congr {mass other : Ω → ℚ}
    (h : IsRationalLaw mass) (hother : IsRationalLaw other) (heq : mass = other) :
    h.toMeasure = hother.toMeasure := by
  subst other
  rfl

end DufetelleMath.Probability
