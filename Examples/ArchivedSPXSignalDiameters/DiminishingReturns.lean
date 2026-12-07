import Examples.ArchivedSPXSignalDiameters.August1545

/-! The original counterexample to diminishing returns for quote acquisition. -/

open Set

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.August1545

/-- The worst price diameter for the reported five-basis-point spread of each request. -/
noncomputable def W (legs : Set (Fin 3)) : ℝ := legDiameter first last legs (1 / 2000)

/-- Coupon purchased by itself reduces the worst width by the stated range of basis points. -/
theorem coupon_gain : (67.0908 : ℝ) < 10000 * (W ∅ - W {1}) ∧
    10000 * (W ∅ - W {1}) < (67.0909 : ℝ) := by
  have h₀ : W ∅ ∈ Icc (LegsNone.lower : ℝ) (LegsNone.upper : ℝ) := by
    simpa [W, LegsNone.leg, LegsNone.width] using LegsNone.bracket
  have h₁ : W {1} ∈ Icc (Legs1.lower : ℝ) (Legs1.upper : ℝ) := by
    simpa [W, Legs1.leg, Legs1.width] using Legs1.bracket
  have hl : (67.0908 : ℝ) < 10000 * ((LegsNone.lower : ℝ) - (Legs1.upper : ℝ)) := by
    norm_num [LegsNone.lower, Legs1.upper]
  have hu : 10000 * ((LegsNone.upper : ℝ) - (Legs1.lower : ℝ)) < (67.0909 : ℝ) := by
    norm_num [LegsNone.upper, Legs1.lower]
  exact ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩

/-- Coupon purchased after recall reduces the worst width by a larger number of basis points. -/
theorem coupon_gain_after_recall : (169.0554 : ℝ) < 10000 * (W {0} - W {0, 1}) ∧
    10000 * (W {0} - W {0, 1}) < (169.0555 : ℝ) := by
  have h₀ : W {0} ∈ Icc (Legs0.lower : ℝ) (Legs0.upper : ℝ) := by
    simpa [W, Legs0.leg, Legs0.width] using Legs0.bracket
  have h₁ : W {0, 1} ∈ Icc (Legs01.lower : ℝ) (Legs01.upper : ℝ) := by
    have he : ({1, 0} : Set (Fin 3)) = {0, 1} := by ext i; simp [or_comm]
    simpa [W, Legs01.leg, Legs01.width, Matrix.range_cons_cons_empty, he] using Legs01.bracket
  have hl : (169.0554 : ℝ) < 10000 * ((Legs0.lower : ℝ) - (Legs01.upper : ℝ)) := by
    norm_num [Legs0.lower, Legs01.upper]
  have hu : 10000 * ((Legs0.upper : ℝ) - (Legs01.lower : ℝ)) < (169.0555 : ℝ) := by
    norm_num [Legs0.upper, Legs01.lower]
  exact ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩

/-- The gain `W ∅ - W A` violates the diminishing-returns characterization of submodularity. -/
theorem not_diminishing_returns : ¬ ∀ A B : Set (Fin 3), A ⊆ B → ∀ i ∉ B,
    (W ∅ - W (insert i B)) - (W ∅ - W B) ≤ (W ∅ - W (insert i A)) - (W ∅ - W A) := by
  intro h
  have he : insert (1 : Fin 3) ({0} : Set (Fin 3)) = {0, 1} := by
    ext i
    simp [or_comm]
  have hbad := h ∅ {0} (empty_subset _) 1 (by simp)
  rw [he, insert_empty_eq] at hbad
  linarith [coupon_gain.2, coupon_gain_after_recall.1]

end DufetelleMath.Examples.ArchivedSPXPrimal.Information.August1545
