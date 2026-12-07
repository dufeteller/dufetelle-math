import Foundations.Probability.RationalFiniteLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Finite real probability measures with rational locations and weights. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DufetelleMath.Probability

/-- A normalized rational mass vector at finitely many rational points. -/
structure RationalAtomicLaw (I : Type*) [Fintype I] where
  node : I → ℚ
  mass : I → ℚ
  valid : IsRationalLaw mass

namespace RationalAtomicLaw

variable {I J : Type*} [Fintype I] [Fintype J] (law : RationalAtomicLaw I)

/-- Interpret the source data as a measure on the actual price axis. -/
noncomputable def toMeasure : Measure ℝ :=
  ∑ i, ENNReal.ofReal (law.mass i : ℝ) • Measure.dirac (law.node i : ℝ)

theorem toMeasure_apply (s : Set ℝ) (hs : MeasurableSet s) :
    law.toMeasure s =
      ∑ i, s.indicator (fun _ => ENNReal.ofReal (law.mass i : ℝ)) (law.node i : ℝ) := by
  classical
  rw [toMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (law.node i : ℝ) ∈ s <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hs, Set.indicator, hi]

instance : IsProbabilityMeasure law.toMeasure := by
  constructor
  rw [law.toMeasure_apply univ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (law.valid.1 i))]
  have hh : ∑ i, (law.mass i : ℝ) = 1 := by exact_mod_cast law.valid.2
  rw [hh, ENNReal.ofReal_one]

/-- The probability measure corresponding to the exact finite data. -/
noncomputable def probability : ProbabilityMeasure ℝ := law.toMeasure.toProbabilityMeasure

/-- Rational atom mass, accounting for repeated locations. -/
def atomMass (r : ℚ) : ℚ := ∑ i, if law.node i = r then law.mass i else 0

theorem measureReal_singleton (r : ℚ) :
    law.toMeasure.real {(r : ℝ)} = (law.atomMass r : ℝ) := by
  rw [Measure.real, law.toMeasure_apply _ (measurableSet_singleton _)]
  classical
  simp only [Set.indicator, mem_singleton_iff, Rat.cast_inj]
  have he (i : I) : (if law.node i = r then ENNReal.ofReal (law.mass i : ℝ) else 0) =
      ENNReal.ofReal ((if law.node i = r then law.mass i else 0 : ℚ) : ℝ) := by
    split <;> simp
  simp only [he]
  have hm (i : I) : 0 ≤ (if law.node i = r then law.mass i else 0 : ℚ) := by
    split <;> simp [law.valid.1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (hm i)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => Rat.cast_nonneg.mpr (hm i))]
  unfold atomMass
  push_cast
  rfl

/-- Relocate any atom at the given rational reserve point. -/
def relocate (r s : ℚ) : RationalAtomicLaw I where
  node i := if law.node i = r then s else law.node i
  mass := law.mass
  valid := law.valid

/-- Relocation agrees with removing exactly the original atom and restoring
its mass at the new point as real measures. -/
theorem toMeasure_relocate (r s : ℚ) :
    (law.relocate r s).toMeasure = law.toMeasure.restrict ({(r : ℝ)} : Set ℝ)ᶜ +
      law.toMeasure {(r : ℝ)} • Measure.dirac (s : ℝ) := by
  classical
  ext t ht
  rw [(law.relocate r s).toMeasure_apply _ ht, Measure.add_apply, Measure.restrict_apply ht,
    Measure.smul_apply, Measure.dirac_apply' _ ht,
    law.toMeasure_apply _ (ht.inter (measurableSet_singleton _).compl),
    law.toMeasure_apply _ (measurableSet_singleton _), smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : law.node i = r
  · subst r
    by_cases hz : (s : ℝ) ∈ t <;> simp [relocate, hz]
  · have hh : (law.node i : ℝ) ≠ (r : ℝ) := by exact_mod_cast hn
    by_cases hz : (law.node i : ℝ) ∈ t <;> simp [relocate, hn, hh, hz, Set.indicator]

/-- Apply the exact rational mixture of two laws. -/
def mix (other : RationalAtomicLaw J) (t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    RationalAtomicLaw (I ⊕ J) where
  node := Sum.elim law.node other.node
  mass := Sum.elim (fun i => (1 - t) * law.mass i) (fun j => t * other.mass j)
  valid := by
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · exact mul_nonneg (sub_nonneg.mpr ht1) (law.valid.1 i)
      · exact mul_nonneg ht (other.valid.1 j)
    · simp [Fintype.sum_sum_type, ← Finset.mul_sum, law.valid.2, other.valid.2]

theorem toMeasure_mix (other : RationalAtomicLaw J) (t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (law.mix other t ht ht1).toMeasure =
      ENNReal.ofReal (1 - (t : ℝ)) • law.toMeasure + ENNReal.ofReal (t : ℝ) • other.toMeasure := by
  simp only [toMeasure, mix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, Finset.smul_sum]
  have htR : 0 ≤ (t : ℝ) := Rat.cast_nonneg.mpr ht
  have ht1R : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht1)
  simp only [ENNReal.ofReal_mul htR, ENNReal.ofReal_mul ht1R, mul_smul]

end RationalAtomicLaw

end DufetelleMath.Probability
