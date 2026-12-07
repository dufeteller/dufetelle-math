import Foundations.Optimization.RationalCertificate

/-! Row selection for exact certificates with sparse multipliers. -/

namespace DufetelleMath.Optimization.LinearProblem

variable {I J L R : Type*}

/-- Retain the objective and mass budget and keep only the selected constraint rows.
The selection may reorder rows. -/
def selectRows (problem : LinearProblem I J R) (row : L → I) : LinearProblem L J R where
  matrix l := problem.matrix (row l)
  rows l := problem.rows (row l)
  objective := problem.objective
  massBudget := problem.massBudget

open scoped BigOperators

variable [Fintype J]

/-- Every solution of the original problem satisfies the selected constraints. -/
theorem Feasible.selectRows [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {problem : LinearProblem I J R} {x : J → R} (h : problem.Feasible x) (row : L → I) :
    (problem.selectRows row).Feasible x :=
  ⟨h.1, fun l => h.2.1 (row l), h.2.2⟩

/-- Acceptance on the active rows of a sparse rational dual bounds the objective
on every real feasible vector of the original program. -/
theorem verifyUpper_selected_sound_real [Fintype L] (problem : LinearProblem I J ℚ) (row : L → I)
    {certificate : UpperCertificate L ℚ} {bound : ℚ}
    (h : (problem.selectRows row).verifyUpper certificate bound = true)
    {x : J → ℝ} (hx : problem.toReal.Feasible x) :
    dot problem.toReal.objective x ≤ (bound : ℝ) :=
  (problem.selectRows row).verifyUpper_sound_real h (hx.selectRows row)

end DufetelleMath.Optimization.LinearProblem
