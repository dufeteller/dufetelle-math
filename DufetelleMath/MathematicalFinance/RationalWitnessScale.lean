import DufetelleMath.MathematicalFinance.MarketWitnessReuse

/-! Rational evaluation of the witness scale used in the real quote problem. -/

namespace DufetelleMath.MathematicalFinance.MarketInformation

/-- The executable rational mixing factor is the same factor used by the real witness theorem. -/
@[simp] theorem cast_witnessScale {I : Type*} (queries : Finset I) (width gap : I → ℚ) :
    ((witnessScale queries width gap : ℚ) : ℝ) =
      witnessScale queries (fun i => (width i : ℝ)) (fun i => (gap i : ℝ)) := by
  let C := insert (1 : ℚ) ((queries.filter fun i => 0 < gap i).image fun i => width i / gap i)
  let D := insert (1 : ℝ) ((queries.filter fun i => 0 < (gap i : ℝ)).image
    fun i => (width i : ℝ) / (gap i : ℝ))
  have hC : C.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  change (C.min' hC : ℝ) = D.min' hD
  have he : C.image (fun q : ℚ => (q : ℝ)) = D := by
    ext x
    simp only [C, D, Finset.image_insert, Rat.cast_one, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter, Rat.cast_pos]
    constructor
    · rintro (rfl | ⟨q, ⟨i, hi, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, (Rat.cast_div _ _).symm⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨width i / gap i, ⟨i, hi, rfl⟩, Rat.cast_div _ _⟩
  apply le_antisymm
  · apply Finset.le_min'
    intro x hx
    rw [← he] at hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Rat.cast_le.mpr (Finset.min'_le _ _ ha)
  · apply Finset.min'_le
    rw [← he]
    exact Finset.mem_image.mpr ⟨_, Finset.min'_mem C hC, rfl⟩

end DufetelleMath.MathematicalFinance.MarketInformation
