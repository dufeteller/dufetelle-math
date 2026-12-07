import Foundations.Optimization.ConvexEnvelopeTable

/-! Stability of the upper envelope with respect to the final coupon rate. -/

open Set

namespace DufetelleMath.Optimization.ConvexEnvelope

/-- A common slope bound transfers to the whole envelope once its lines are
bounded above at a single coupon. -/
theorem familyValue_abs_sub_le {M : Type*} [Nonempty M] (line : M → AffineLine ℝ) (L U : ℝ)
    (hL : ∀ m, |(line m).slope| ≤ L) (hU : ∀ m, (line m).eval 0 ≤ U) (x y : ℝ) :
    |familyValue line x - familyValue line y| ≤ L * |x - y| := by
  have hline (m : M) (a b : ℝ) : (line m).eval a - (line m).eval b ≤ L * |a - b| := by
    have he : (line m).eval a - (line m).eval b = (line m).slope * (a - b) := by
      simp only [AffineLine.eval]
      ring
    rw [he]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hL m) (abs_nonneg _))
  have hb (t : ℝ) : BddAbove (range fun m => (line m).eval t) := by
    refine ⟨U + L * |t - 0|, ?_⟩
    rintro _ ⟨m, rfl⟩
    linarith [hline m t 0, hU m]
  have le_side (a b : ℝ) : familyValue line a - familyValue line b ≤ L * |a - b| := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty _)
    rintro _ ⟨m, rfl⟩
    have h := le_csSup (hb b) (mem_range_self m)
    change (line m).eval b ≤ familyValue line b at h
    linarith [hline m a b]
  have h := le_side y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, le_side x y⟩

end DufetelleMath.Optimization.ConvexEnvelope
